import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_33605.Reverse
variable {I : Type*} [Fintype I]

def Valid (A : Matrix I I Bool) (p : Equiv.Perm I) := ∀ j, A (p j) j = true
def Paired (A : Matrix I I Bool) (g : Equiv.Perm (I ⊕ I)) := Function.Involutive g ∧
  ∀ j, ∃ i, g (.inl j) = .inr i ∧ A i j = true

def swing (p : Equiv.Perm I) : I ⊕ I → I ⊕ I
  | .inl j => .inr (p j)
  | .inr i => .inl (p.symm i)

theorem swing_swing (p : Equiv.Perm I) : Function.Involutive (swing p) := by
  intro u
  cases u <;> simp [swing]
def doubled (p : Equiv.Perm I) : Equiv.Perm (I ⊕ I) :=
  ⟨swing p,swing p,swing_swing p,swing_swing p⟩
theorem doubled_paired (A : Matrix I I Bool) (p : Equiv.Perm I) (h : Valid A p) :
    Paired A (doubled p) := ⟨swing_swing p,fun j=>⟨p j,rfl,h j⟩⟩

noncomputable def pairingEquiv (A : Matrix I I Bool) :
    {p : Equiv.Perm I // Valid A p} ≃ {g : Equiv.Perm (I ⊕ I) // Paired A g} := by
  classical
  apply Equiv.ofBijective (fun p=>⟨doubled p.val,doubled_paired A p.val p.property⟩)
  constructor
  · intro p q eq
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have e:=congrArg (fun w : {g : Equiv.Perm (I ⊕ I) // Paired A g} => w.val (.inl x)) eq
    exact Sum.inr.inj e
  · rintro ⟨g,inv,good⟩
    have candidates := good
    choose image im_eq ok using candidates
    have inj : Function.Injective image := by
      intro i j eq
      have same : (Sum.inl i : I ⊕ I)=Sum.inl j := by
        apply g.injective
        rw [im_eq i,im_eq j,eq]
      exact Sum.inl.inj same
    let p : Equiv.Perm I := Equiv.ofBijective image ⟨inj,Finite.surjective_of_injective inj⟩
    have ep (i : I) : p i = image i := rfl
    refine ⟨⟨p,fun j=>by rw [ep];exact ok j⟩,Subtype.ext ?_⟩
    apply Equiv.ext
    intro u
    cases u with
    | inl j => exact (im_eq j).symm
    | inr i =>
      have im : g (.inl (p.symm i)) = .inr i := (im_eq _).trans (congrArg Sum.inr (show image (p.symm i)=i from p.apply_symm_apply i))
      exact (inv (.inl (p.symm i))).symm.trans (congrArg g im)

def indicator (A : Matrix I I Bool) : Matrix I I Nat := fun i j=>if A i j then 1 else 0
theorem count_valid [DecidableEq I] (A : Matrix I I Bool) :
    Nat.card {p : Equiv.Perm I // Valid A p} = (indicator A).permanent := by
  classical
  unfold Matrix.permanent
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : Valid A p
  · have allA : ∀ j,A (p j) j=true := h
    simp [h,indicator,allA]
  · have bad : ∃ j, A (p j) j = false := by
      unfold Valid at h
      push_neg at h
      obtain ⟨j,hj⟩:=h
      exact ⟨j,by cases e:A (p j) j <;> simp_all⟩
    obtain ⟨j,hj⟩:=bad
    rw [if_neg h]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [indicator,hj]
theorem count_paired [DecidableEq I] (A : Matrix I I Bool) :
    Nat.card {g : Equiv.Perm (I ⊕ I) // Paired A g} = (indicator A).permanent :=
  (Nat.card_congr (pairingEquiv A)).symm.trans (count_valid A)
end PEqualNP.Outside.L_meta_33605.Reverse

namespace PEqualNP.Outside.L_meta_33605.Reverse
abbrev V (k : ℕ) := Fin (k+k)
def L {k} (j : Fin k) : V k := finSumFinEquiv (Sum.inl j)
def R {k} (i : Fin k) : V k := finSumFinEquiv (Sum.inr i)
theorem left_right {k} (j i : Fin k) : L j < R i := by
  change j.val < k+i.val
  omega
@[simp] theorem left_ne_right {k} (j i : Fin k) : L j ≠ R i := (left_right j i).ne
@[simp] theorem right_ne_left {k} (i j : Fin k) : R i ≠ L j := (left_ne_right j i).symm
@[simp] theorem left_eq {k} (j j' : Fin k) : L j = L j' ↔ j=j' := by
  simp [L]
@[simp] theorem right_eq {k} (i i' : Fin k) : R i = R i' ↔ i=i' := by
  simp [R]
theorem vertex {k} (u : V k) : (∃ j, u=L j) ∨ ∃ i, u=R i := by
  obtain ⟨x,h⟩ := (finSumFinEquiv : (Fin k ⊕ Fin k) ≃ V k).surjective u
  cases x with
  | inl j => exact Or.inl ⟨j,h.symm⟩
  | inr i => exact Or.inr ⟨i,h.symm⟩

def rows {k : ℕ} : Finset (V k) := Finset.univ.image L
def cols {k : ℕ} : Finset (V k) := Finset.univ.image R
def window {k} (j : Fin k) := insert (L j) cols
def ban {k} (A : Matrix (Fin k) (Fin k) Bool) (j : Fin k) :=
  insert (L j) ((Finset.univ.filter (fun i=>A i j=false)).image R)
def positives (k : ℕ) := (List.finRange k).map window
def negatives {k} (A : Matrix (Fin k) (Fin k) Bool) : List (Finset (V k) × Finset (V k)) :=
  (rows,∅)::(cols,∅)::(List.finRange k).map (fun j=>(ban A j,∅))
@[simp] theorem mem_Lrows {k} (j : Fin k) : L j∈rows := by simp [rows]
@[simp] theorem not_Rrows {k} (i : Fin k) : R i∉rows := by simp [rows]
@[simp] theorem mem_Rcols {k} (i : Fin k) : R i∈cols := by simp [cols]
@[simp] theorem not_Lcols {k} (j : Fin k) : L j∉cols := by simp [cols]
@[simp] theorem mem_Lwin {k} (j v : Fin k) : L v∈window j ↔ v=j := by simp [window]
@[simp] theorem mem_Rwin {k} (j i : Fin k) : R i∈window j := by simp [window]
@[simp] theorem mem_Lban {k} (A : Matrix (Fin k) (Fin k) Bool) (j v : Fin k) :
    L v∈ban A j ↔ v=j := by simp [ban]
@[simp] theorem mem_Rban {k} (A : Matrix (Fin k) (Fin k) Bool) (j i : Fin k) :
    R i∈ban A j ↔ A i j=false := by simp [ban]

@[simp] theorem pair_subset {k : ℕ} (u v : V k) (B : Finset (V k)) :
    ({u,v} : Finset (V k))⊆B ↔ u∈B ∧ v∈B := by
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
def admitted {k} (A : Matrix (Fin k) (Fin k) Bool) (u v : V k) : Prop :=
  u<v ∧ ∀ z∈negatives A, ¬({u,v}:Finset (V k))⊆z.1 ∧ ¬({u,v}:Finset (V k))⊆z.2
theorem admitted_iff {k} (A : Matrix (Fin k) (Fin k) Bool) (u v : V k) :
    admitted A u v ↔ ∃ j i, u=L j ∧ v=R i ∧ A i j=true := by
  constructor
  · rintro ⟨lt,ok⟩
    rcases vertex u with ⟨j,rfl⟩ | ⟨i,rfl⟩
    · rcases vertex v with ⟨j',rfl⟩ | ⟨i,rfl⟩
      · exact False.elim ((ok (rows,∅) (by simp [negatives])).1 (by simp))
      · refine ⟨j,i,rfl,rfl,?_⟩
        cases e:A i j with
        | true => rfl
        | false =>
          have hz : (ban A j,∅)∈negatives A := by simp [negatives,List.mem_map]
          exact False.elim ((ok _ hz).1 (by simp [e]))
    · rcases vertex v with ⟨j,rfl⟩ | ⟨i',rfl⟩
      · exact False.elim ((left_right j i).asymm lt)
      · exact False.elim ((ok (cols,∅) (by simp [negatives])).1 (by simp))
  · rintro ⟨j,i,rfl,rfl,edge⟩
    refine ⟨left_right j i,?_⟩
    intro z hz
    simp only [negatives,List.mem_cons,List.mem_map] at hz
    rcases hz with rfl | rfl | ⟨j',_,rfl⟩
    · simp
    · simp
    · by_cases eq : j=j'
      · subst j';simp [edge]
      · simp [eq]

theorem same_row {k} (A : Matrix (Fin k) (Fin k) Bool) (Q : Finset (V k)) (hQ : Q∈positives k)
    (u v w z : V k) (e : admitted A u v) (f : admitted A w z)
    (he : ({u,v}:Finset (V k))⊆Q) (hf : ({w,z}:Finset (V k))⊆Q) :
    ¬Disjoint ({u,v}:Finset (V k)) {w,z} := by
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hQ
  obtain ⟨i,t,rfl,rfl,_⟩:=(admitted_iff A u v).mp e
  obtain ⟨i',t',rfl,rfl,_⟩:=(admitted_iff A w z).mp f
  have eq : i=j := (mem_Lwin j i).mp (he (by simp))
  have eq' : i'=j := (mem_Lwin j i').mp (hf (by simp))
  subst i;subst i'
  exact fun d=>Finset.disjoint_left.mp d (show L j∈({L j,R t}:Finset (V k)) by simp) (show L j∈({L j,R t'}:Finset (V k)) by simp)
theorem residual_color {k} (A : Matrix (Fin k) (Fin k) Bool) (u v : V k) (e : admitted A u v) :
    decide (u∈cols)≠decide (v∈cols) := by
  obtain ⟨i,j,rfl,rfl,_⟩:=(admitted_iff A u v).mp e
  simp
theorem number_banks {k} (A : Matrix (Fin k) (Fin k) Bool) :
    (positives k).length=k ∧ (negatives A).length=k+2 := by simp [positives,negatives]
end PEqualNP.Outside.L_meta_33605.Reverse

-- Equality characterization ported from lean/PEqualNP/Outside/L_meta_32050.lean at
-- 028e3e4ddd2da65f69b2c0c6ffad3ab1bf2092b9; scope renamed, reduction-specific code omitted.
namespace PEqualNP.Outside.L_meta_33605_aux.Circuits
section
namespace L8.R012.TightReadOnce
open PEqualNP.CircuitLowerBounds
def a3 (gs:List Gate) (w:List Bool):List Bool :=
  gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) w
theorem a91 (C:Circuit) (x:List Bool):C.wires x=a3 C.gates x:=rfl
theorem a18 (gs gs':List Gate) (w:List Bool) :
    a3 (gs++gs') w=a3 gs' (a3 gs w):=by
  simp [a3,List.foldl_append]
theorem a39 (gs:List Gate):∀ w:List Bool,
    ∃ t:List Bool,a3 gs w=w++t∧t.length=gs.length:=by
  induction gs with
  | nil=>intro w;exact ⟨[],by simp [a3],rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i=>w.getD i false) :: t,?_,by simp [hl]⟩
    have:a3 (g :: gs) w
        = a3 gs (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]):=rfl
    rw [this,ht];simp
theorem a12 (gs:List Gate) (w:List Bool) :
    (a3 gs w).length=w.length+gs.length:=by
  obtain ⟨t,ht,hl⟩:=a39 gs w
  rw [ht];simp [hl]
theorem a28 (gs:List Gate) (w:List Bool) (i:ℕ) (h:i < w.length) :
    (a3 gs w).getD i false=w.getD i false:=by
  obtain ⟨t,ht,_⟩:=a39 gs w
  rw [ht,List.getD_append _ _ _ _ h]
def Ok (g:Gate):Prop :=
  g.inputs.length ≤ 2
variable {n:ℕ}
theorem a8 {α : Type} (L:List α) (S d : α) (j:ℕ) (h:j≠L.length) :
    (L++[S]).getD j d=L.getD j d:=by
  by_cases hj:j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by omega)]
theorem a7 {α : Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
  simp
def reads (g:Gate):List ℕ :=
  match g.op with
  | .not=>g.inputs.take 1
  | _=>g.inputs
theorem a84 (g:Gate):(reads g).length ≤ g.inputs.length:=by
  cases h:g.op <;> simp [reads,h,Nat.min_le_right]
def a9 (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
  ((reads g).map fun a=>L.getD a ∅).foldr (· ∪ ·) ∅
theorem a60 (l:List ℕ) (F:ℕ → Finset (Fin n)) (i:Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
  induction l with
  | nil=>simp
  | cons b l ih=>simp [ih]
theorem a27 (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
    i ∈ a9 L g↔∃ a ∈ reads g,i ∈ L.getD a ∅ :=
  a60 _ _ _
def a37 (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
  gs.foldl (fun L g=>L++[a9 L g]) L
def a6 (n:ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n=>{i}
def Agree (x y:Fin n → Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
  L.length=w.length∧w.length=w'.length ∧
    ∀ j:ℕ,(∀ i ∈ L.getD j ∅,x i=y i) → w.getD j false=w'.getD j false
theorem a56 (g:Gate) (w w':List Bool)
    (h:∀ a ∈ reads g,w.getD a false=w'.getD a false) :
    g.op.eval (g.inputs.map fun a=>w.getD a false) =
      g.op.eval (g.inputs.map fun a=>w'.getD a false):=by
  by_cases hn:g.op = .not
  · rw [hn]
    cases hi:g.inputs with
    | nil=>simp [GateOp.eval,hi]
    | cons a l =>
      have ha:=h a (by simp [reads,hn,hi])
      change (!w.getD a false) = !w'.getD a false
      rw [ha]
  · have he:g.inputs.map (fun a=>w.getD a false) =
        g.inputs.map (fun a=>w'.getD a false):=by
      apply List.map_congr_left
      intro a ha
      exact h a (by cases ho:g.op <;> simp_all [reads])
    rw [he]
theorem a40 (x y:Fin n → Bool) (gs:List Gate) :
    ∀ (L:List (Finset (Fin n))) (w w':List Bool),Agree x y L w w' →
      Agree x y (a37 gs L) (a3 gs w) (a3 gs w'):=by
  induction gs with
  | nil=>intro L w w' h;exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1,h2,h3⟩:=h
    apply ih (L++[a9 L g])
      (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)])
      (w'++[g.op.eval (g.inputs.map fun i=>w'.getD i false)])
    refine ⟨by simp [h1],by simp [h2],?_⟩
    intro j hj
    by_cases hjl:j=L.length
    · subst hjl
      rw [a7] at hj
      rw [h1,a7,h2,a7]
      apply a56
      intro a ha
      exact h3 a (fun i hi=>hj i ((a27 L g i).2 ⟨a,ha,hi⟩))
    · rw [a8 _ _ _ _ hjl] at hj
      rw [a8 _ _ _ _ (by omega),a8 _ _ _ _ (by omega)]
      exact h3 j hj
theorem a58 (x y:Fin n → Bool) :
    Agree x y (a6 n) (List.ofFn x) (List.ofFn y):=by
  refine ⟨by simp [a6],by simp,?_⟩
  intro j hj
  by_cases hjn:j < n
  · have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [a6,hjn])
    simp [hjn,hx]
  · rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by simp;omega)]
def Cnt (t:ℕ) (L:List (Finset (Fin n))):Prop :=
  ∀ W:Finset ℕ,(W.biUnion fun j=>L.getD j ∅).card ≤ t+W.card
theorem a47:Cnt 0 (a6 n):=by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add,Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn:j < n
  · simp [a6,hjn]
  · rw [List.getD_eq_default _ _ (by simp [a6];omega)];simp
theorem a87 (t:ℕ) (L:List (Finset (Fin n))) (g:Gate) (hg:g.inputs.length ≤ 2)
    (h:Cnt t L):Cnt (t+1) (L++[a9 L g]):=by
  intro W
  by_cases hW:L.length ∈ W
  · have hsub:(W.biUnion fun j=>(L++[a9 L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ (reads g).toFinset).biUnion fun j=>L.getD j ∅):=by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j,hjW,hij⟩:=hi
      by_cases hjl:j=L.length
      · subst hjl
        rw [a7] at hij
        obtain ⟨a,ha,hia⟩:=(a27 L g i).1 hij
        exact ⟨a,Finset.mem_union_right _ (List.mem_toFinset.2 ha),hia⟩
      · rw [a8 _ _ _ _ hjl] at hij
        exact ⟨j,Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl,hjW⟩),hij⟩
    have hc1:(W.erase L.length ∪ (reads g).toFinset).card ≤ (W.card - 1)+2:=by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) (le_trans (a84 g) hg)) _
    have hWpos:1 ≤ W.card:=Finset.card_pos.2 ⟨_,hW⟩
    have:=h (W.erase L.length ∪ (reads g).toFinset)
    have:=Finset.card_le_card hsub
    omega
  · have heq:(W.biUnion fun j=>(L++[a9 L g]).getD j ∅)
        = (W.biUnion fun j=>L.getD j ∅):=by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact a8 _ _ _ _ (fun e=>hW (e ▸ hj))
    rw [heq]
    have:=h W
    omega
theorem a53 (gs:List Gate):∀ (t:ℕ) (L:List (Finset (Fin n))),
    (∀ g ∈ gs,Ok g) → Cnt t L → Cnt (t+gs.length) (a37 gs L):=by
  induction gs with
  | nil=>intro t L _ h;exact h
  | cons g gs ih =>
    intro t L hok h
    have:=ih (t+1) (L++[a9 L g]) (fun g' hg'=>hok g' (List.mem_cons_of_mem _ hg'))
      (a87 t L g (hok g List.mem_cons_self) h)
    rw [List.length_cons,show t+(gs.length+1)=t+1+gs.length by omega]
    exact this
theorem a20 (C:Circuit) (n k w:Nat)
    (hk:k ≤ C.gates.length) (hw:w < n+k) (x:Fin n → Bool) :
    (C.wires (List.ofFn x)).getD w false =
      (a3 (C.gates.take k) (List.ofFn x)).getD w false:=by
  change (a3 C.gates (List.ofFn x)).getD w false=_
  conv_lhs=>rw [← List.take_append_drop k C.gates]
  rw [a18]
  apply a28
  rw [a12]
  simpa [List.length_take,Nat.min_eq_left hk] using hw
theorem a70 (C:Circuit) (n k w:Nat)
    (hk:k ≤ C.gates.length) (hw:w < n+k)
    (hfan:∀ g ∈ C.gates,g.inputs.length ≤ 2) :
    ∃ S:Finset (Fin n),S.card ≤ k+1 ∧
      ∀ x y:Fin n → Bool,(∀ i ∈ S,x i=y i) →
        (C.wires (List.ofFn x)).getD w false =
          (C.wires (List.ofFn y)).getD w false:=by
  let S:=(a37 (C.gates.take k) (a6 n)).getD w ∅
  refine ⟨S,?_,?_⟩
  · have hc:=a53 (C.gates.take k) 0 (a6 n)
      (fun g hg=>hfan g (List.mem_of_mem_take hg)) a47 {w}
    simpa only [Finset.singleton_biUnion,Finset.card_singleton,zero_add,
      List.length_take,Nat.min_eq_left hk] using hc
  · intro x y heq
    rw [a20 C n k w hk hw x,a20 C n k w hk hw y]
    exact (a40 x y (C.gates.take k) _ _ _ (a58 x y)).2.2 w heq
theorem a41 (C:Circuit) (n k w:Nat)
    (hk:k ≤ C.gates.length) (hw:w < n+k)
    (hfan:∀ g ∈ C.gates,g.inputs.length ≤ 2)
    (E:Finset (Fin n))
    (hsens:∀ i ∈ E,∃ x y:Fin n → Bool,
      (∀ j,j≠i → x j=y j) ∧
        (C.wires (List.ofFn x)).getD w false ≠
          (C.wires (List.ofFn y)).getD w false) :
    E.card ≤ k+1:=by
  obtain ⟨S,hcard,hdep⟩:=a70 C n k w hk hw hfan
  apply le_trans (Finset.card_le_card (t:=S) ?_) hcard
  intro i hi
  by_contra hni
  obtain ⟨x,y,hxy,hne⟩:=hsens i hi
  apply hne (hdep x y ?_)
  intro j hj
  apply hxy j
  intro hji
  subst j
  exact hni hj
def RO (S:Finset (Fin n)) (f:(Fin n → Bool) → Bool):Prop :=
  ∀ Q:Finset (Fin n) → ((Fin n → Bool) → Bool) → Prop,
    (∀ i:Fin n,Q {i} (fun x=>x i)) →
    (∀ A B a b,Disjoint A B → Q A a → Q B b →
      Q (A ∪ B) (fun x=>a x && b x)∧Q (A ∪ B) (fun x=>a x || b x)) → Q S f
theorem a34 (i:Fin n):RO {i} (fun x=>x i):=fun _ hl _=>hl i
theorem ro_and {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b) :
    RO (A ∪ B) (fun x=>a x && b x) :=
  fun Q hl hj=>(hj A B a b hd (ha Q hl hj) (hb Q hl hj)).1
theorem ro_or {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b) :
    RO (A ∪ B) (fun x=>a x || b x) :=
  fun Q hl hj=>(hj A B a b hd (ha Q hl hj) (hb Q hl hj)).2
def Fam (L:List (Finset (Fin n))) (F:ℕ → (Fin n → Bool) → Bool) (W:Finset ℕ):Prop :=
  (∀ w ∈ W,RO (L.getD w ∅) (F w)) ∧
  (∀ w ∈ W,∀ v ∈ W,w≠v → Disjoint (L.getD w ∅) (L.getD v ∅))
def Tight (t:ℕ) (L:List (Finset (Fin n))) (F:ℕ → (Fin n → Bool) → Bool):Prop :=
  ∀ W:Finset ℕ,(W.biUnion fun j=>L.getD j ∅).card=t+W.card → Fam L F W
theorem a71:Tight 0 (a6 n) (fun j x=>(List.ofFn x).getD j false):=by
  intro W heq
  have hvalid:∀ j ∈ W,j < n:=by
    intro j hj
    by_contra hn
    have hz:(a6 n).getD j ∅ = ∅ :=
      List.getD_eq_default _ _ (by simp [a6];omega)
    have he:=heq
    rw [← Finset.insert_erase hj,Finset.biUnion_insert,hz,Finset.empty_union] at he
    rw [Finset.insert_erase hj] at he
    have hc:=a47 (n:=n) (W.erase j)
    have hcard:=Finset.card_erase_add_one hj
    omega
  constructor
  · intro j hj
    have hv:=hvalid j hj
    have hs:(a6 n).getD j ∅ = {⟨j,hv⟩}:=by simp [a6,hv]
    have hf:(fun x:Fin n → Bool=>(List.ofFn x).getD j false)=(fun x=>x ⟨j,hv⟩):=by
      funext x;simp [hv]
    rw [hs]
    change RO {⟨j,hv⟩} (fun x:Fin n → Bool=>(List.ofFn x).getD j false)
    rw [hf]
    exact a34 _
  · intro j hj k hk hne
    have hjn:=hvalid j hj
    have hkn:=hvalid k hk
    simpa [a6,hjn,hkn,Fin.ext_iff] using hne
theorem a78 (L:List (Finset (Fin n))) (g:Gate) (W:Finset ℕ)
    (hW:L.length ∈ W) :
    (W.biUnion fun j=>(L++[a9 L g]).getD j ∅) =
      ((W.erase L.length ∪ (reads g).toFinset).biUnion fun j=>L.getD j ∅):=by
  ext i
  constructor
  · intro hi
    rw [Finset.mem_biUnion] at hi ⊢
    obtain ⟨j,hjW,hij⟩:=hi
    by_cases hjl:j=L.length
    · subst hjl
      rw [a7] at hij
      obtain ⟨a,ha,hia⟩:=(a27 L g i).1 hij
      exact ⟨a,Finset.mem_union_right _ (List.mem_toFinset.2 ha),hia⟩
    · rw [a8 _ _ _ _ hjl] at hij
      exact ⟨j,Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl,hjW⟩),hij⟩
  · intro hi
    obtain ⟨j,hj,hi⟩:=Finset.mem_biUnion.mp hi
    rcases Finset.mem_union.mp hj with hj | hj
    · refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_of_mem_erase hj,?_⟩
      rw [a8 _ _ _ _ (Finset.ne_of_mem_erase hj)]
      exact hi
    · refine Finset.mem_biUnion.mpr ⟨L.length,hW,?_⟩
      rw [a7]
      exact (a27 L g i).mpr ⟨j,List.mem_toFinset.mp hj,hi⟩
theorem a62 (g:Gate)
    (ho:g.op = .and∨g.op = .or∨g.op = .not)
    (hlen:g.inputs.length ≤ 2) (hcard:(reads g).toFinset.card=2) :
    ∃ a b,g.inputs=[a,b]∧a≠b∧(g.op = .and∨g.op = .or):=by
  have hn:g.op ≠ .not:=by
    intro hn
    have hc:=List.toFinset_card_le (reads g)
    have hl:(reads g).length ≤ 1:=by simp [reads,hn]
    omega
  have hop:g.op = .and∨g.op = .or:=by rcases ho with h | h | h <;> simp_all
  have hr:reads g=g.inputs:=by rcases hop with h | h <;> simp [reads,h]
  rw [hr] at hcard
  rcases hi:g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
  · simp [hi] at hcard
  · simp [hi] at hcard
  · refine ⟨a,b,rfl,?_,hop⟩
    intro hab
    simp [hi,hab] at hcard
  · simp [hi] at hlen
def nextF (L:List (Finset (Fin n))) (F:ℕ → (Fin n → Bool) → Bool) (g:Gate)
    (j:ℕ) (x:Fin n → Bool):Bool :=
  if j=L.length then g.op.eval (g.inputs.map fun a=>F a x) else F j x
theorem a80 (t:ℕ) (L:List (Finset (Fin n))) (F:ℕ → (Fin n → Bool) → Bool)
    (g:Gate) (ho:g.op = .and∨g.op = .or∨g.op = .not) (hlen:g.inputs.length ≤ 2)
    (hc:Cnt t L) (ht:Tight t L F) :
    Tight (t+1) (L++[a9 L g]) (nextF L F g):=by
  intro W heq
  have hW:L.length ∈ W:=by
    by_contra hn
    have hU:(W.biUnion fun j=>(L++[a9 L g]).getD j ∅) =
        (W.biUnion fun j=>L.getD j ∅):=by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact a8 _ _ _ _ (fun h=>hn (h ▸ hj))
    rw [hU] at heq
    have:=hc W
    omega
  let E:=W.erase L.length
  let B:=(reads g).toFinset
  let P:=E ∪ B
  have hEc:E.card+1=W.card:=Finset.card_erase_add_one hW
  have hBc:B.card ≤ 2:=le_trans (List.toFinset_card_le _) (le_trans (a84 g) hlen)
  have hPc:P.card ≤ E.card+B.card:=Finset.card_union_le _ _
  have hU:(W.biUnion fun j=>(L++[a9 L g]).getD j ∅) =
      (P.biUnion fun j=>L.getD j ∅):=a78 L g W hW
  rw [hU] at heq
  have hcP:=hc P
  have hB2:B.card=2:=by omega
  have hPexact:P.card=E.card+B.card:=by omega
  have hTexact:(P.biUnion fun j=>L.getD j ∅).card=t+P.card:=by omega
  have hEB:Disjoint E B:=Finset.card_union_eq_card_add_card.mp hPexact
  obtain ⟨a,b,hin,hab,hop⟩:=a62 g ho hlen hB2
  have hreads:reads g=[a,b]:=by rcases hop with h | h <;> simp [reads,h,hin]
  have haB:a ∈ B:=by simp [B,hreads]
  have hbB:b ∈ B:=by simp [B,hreads]
  have haP:a ∈ P:=Finset.mem_union_right _ haB
  have hbP:b ∈ P:=Finset.mem_union_right _ hbB
  have hF:=ht P hTexact
  have hEP:E ⊆ P:=Finset.subset_union_left
  have hneA:∀ w ∈ E,w≠a:=by
    intro w hw hwa;subst w
    exact Finset.disjoint_left.mp hEB hw haB
  have hneB:∀ w ∈ E,w≠b:=by
    intro w hw hwb;subst w
    exact Finset.disjoint_left.mp hEB hw hbB
  have hS:a9 L g=L.getD a ∅ ∪ L.getD b ∅ := by simp [a9,hreads]
  have hnew:RO (a9 L g) (nextF L F g L.length):=by
    rw [hS]
    have hd:=hF.2 a haP b hbP hab
    rcases hop with hop | hop
    · have hf:nextF L F g L.length=(fun x=>F a x && F b x):=by
        funext x;simp [nextF,hin,hop,GateOp.eval]
      rw [hf];exact ro_and hd (hF.1 a haP) (hF.1 b hbP)
    · have hf:nextF L F g L.length=(fun x=>F a x || F b x):=by
        funext x;simp [nextF,hin,hop,GateOp.eval]
      rw [hf];exact ro_or hd (hF.1 a haP) (hF.1 b hbP)
  have hother:∀ w ∈ E,(L++[a9 L g]).getD w ∅ = L.getD w ∅ :=
    fun w hw=>a8 _ _ _ _ (Finset.ne_of_mem_erase hw)
  have hnewdis:∀ w ∈ E,Disjoint (a9 L g) (L.getD w ∅):=by
    intro w hw
    rw [hS,Finset.disjoint_union_left]
    exact ⟨hF.2 a haP w (hEP hw) (hneA w hw).symm,
      hF.2 b hbP w (hEP hw) (hneB w hw).symm⟩
  constructor
  · intro w hw
    by_cases hwk:w=L.length
    · subst w
      rw [a7]
      exact hnew
    · have hwE:w ∈ E:=Finset.mem_erase.mpr ⟨hwk,hw⟩
      rw [hother w hwE]
      have hf:nextF L F g w=F w:=by funext x;simp [nextF,hwk]
      rw [hf]
      exact hF.1 w (hEP hwE)
  · intro w hw v hv hne
    by_cases hwk:w=L.length
    · subst w
      have hvE:v ∈ E:=Finset.mem_erase.mpr ⟨hne.symm,hv⟩
      rw [a7,hother v hvE]
      exact hnewdis v hvE
    · have hwE:w ∈ E:=Finset.mem_erase.mpr ⟨hwk,hw⟩
      rw [hother w hwE]
      by_cases hvk:v=L.length
      · subst v
        rw [a7]
        exact (hnewdis w hwE).symm
      · have hvE:v ∈ E:=Finset.mem_erase.mpr ⟨hvk,hv⟩
        rw [hother v hvE]
        exact hF.2 w (hEP hwE) v (hEP hvE) hne
theorem a59 (gs:List Gate):∀ (t:ℕ) (L:List (Finset (Fin n)))
    (v:(Fin n → Bool) → List Bool),(∀ x,(v x).length=L.length) →
    (∀ g ∈ gs,(g.op = .and∨g.op = .or∨g.op = .not)∧g.inputs.length ≤ 2) →
    Cnt t L → Tight t L (fun j x=>(v x).getD j false) →
    Tight (t+gs.length) (a37 gs L) (fun j x=>(a3 gs (v x)).getD j false):=by
  induction gs with
  | nil=>intro t L v hv _ hc ht;exact ht
  | cons g gs ih =>
    intro t L v hv hg hc ht
    let v':=fun x:Fin n → Bool=>v x++[g.op.eval (g.inputs.map fun a=>(v x).getD a false)]
    have hv':∀ x,(v' x).length=(L++[a9 L g]).length:=by
      intro x;simp [v',hv x]
    have hf:(fun j x=>(v' x).getD j false) =
        nextF L (fun j x=>(v x).getD j false) g:=by
      funext j x
      by_cases hj:j=L.length
      · subst j
        simp only [nextF,ite_true]
        dsimp only [v']
        rw [← hv x,a7]
      · simp only [nextF,hj,ite_false]
        exact a8 _ _ _ _ (by rw [hv x];exact hj)
    have hgg:=hg g List.mem_cons_self
    have ht':Tight (t+1) (L++[a9 L g]) (fun j x=>(v' x).getD j false):=by
      rw [hf]
      exact a80 t L _ g hgg.1 hgg.2 hc ht
    have hres:=ih (t+1) (L++[a9 L g]) v' hv'
      (fun g' h=>hg g' (List.mem_cons_of_mem g h)) (a87 t L g hgg.2 hc) ht'
    simpa only [List.length_cons,show t+(gs.length+1)=t+1+gs.length by omega,
      a37,a3,List.foldl_cons,v'] using hres
theorem a65 (C:Circuit) (n k w:Nat)
    (hk:k ≤ C.gates.length) (hw:w < n+k)
    (hfan:∀ g ∈ C.gates,(g.op = .and∨g.op = .or∨g.op = .not)∧g.inputs.length ≤ 2)
    (E:Finset (Fin n)) (hE:E.card=k+1)
    (hsens:∀ i ∈ E,∃ x y:Fin n → Bool,
      (∀ j,j≠i → x j=y j) ∧
      (C.wires (List.ofFn x)).getD w false≠(C.wires (List.ofFn y)).getD w false) :
    RO E (fun x=>(C.wires (List.ofFn x)).getD w false):=by
  let gs:=C.gates.take k
  let L:=a37 gs (a6 n)
  let S:=L.getD w ∅
  have hlen:gs.length=k:=by simp [gs,List.length_take,Nat.min_eq_left hk]
  have hfan':∀ g ∈ gs,(g.op = .and∨g.op = .or∨g.op = .not)∧g.inputs.length ≤ 2 :=
    fun g hg=>hfan g (List.mem_of_mem_take hg)
  have hc:=a53 gs 0 (a6 n) (fun g hg=>(hfan' g hg).2) a47
  have hSc:S.card ≤ k+1:=by
    have:=hc {w}
    simpa only [Finset.singleton_biUnion,Finset.card_singleton,zero_add,hlen] using this
  have hdep:∀ x y:Fin n → Bool,(∀ i ∈ S,x i=y i) →
      (C.wires (List.ofFn x)).getD w false=(C.wires (List.ofFn y)).getD w false:=by
    intro x y hxy
    rw [a20 C n k w hk hw x,a20 C n k w hk hw y]
    exact (a40 x y gs _ _ _ (a58 x y)).2.2 w hxy
  have hsub:E ⊆ S:=by
    intro i hi
    by_contra hni
    obtain ⟨x,y,hxy,hne⟩:=hsens i hi
    apply hne (hdep x y ?_)
    intro j hj
    exact hxy j (fun h=>hni (h ▸ hj))
  have hES:E=S:=Finset.eq_of_subset_of_card_le hsub (by omega)
  have hT:=a59 gs 0 (a6 n) (fun x=>List.ofFn x)
    (fun x=>by simp [a6]) hfan' a47 a71
  have heq:(({w}:Finset ℕ).biUnion fun j=>L.getD j ∅).card=(0+gs.length)+({w}:Finset ℕ).card:=by
    have hS:S.card=k+1:=by rw [←hES];exact hE
    simpa only [Finset.singleton_biUnion,Finset.card_singleton,zero_add,hlen] using hS
  have hR:=(hT {w} heq).1 w (Finset.mem_singleton_self w)
  change RO S _ at hR
  rw [←hES] at hR
  have hf:(fun x:Fin n → Bool=>(a3 gs (List.ofFn x)).getD w false) =
      (fun x=>(C.wires (List.ofFn x)).getD w false):=by
    funext x;exact (a20 C n k w hk hw x).symm
  change RO E (fun x:Fin n → Bool=>(a3 gs (List.ofFn x)).getD w false) at hR
  rw [hf] at hR
  exact hR
end L8.R012.TightReadOnce
namespace L8.R012.ReadOncePath
open L8.R012.TightReadOnce
variable {n:ℕ} {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
theorem ro_nonempty (h:RO S f):S.Nonempty:=by
  apply h (fun S _=>S.Nonempty)
  · intro i;exact Finset.singleton_nonempty i
  · intro A B a b hd ha hb
    exact ⟨ha.mono Finset.subset_union_left,ha.mono Finset.subset_union_left⟩
theorem a89 (h:RO S f) (x:Fin n → Bool) (hx:∀ i ∈ S,x i=false):f x=false:=by
  apply h (fun S f=>∀ x,(∀ i ∈ S,x i=false) → f x=false) ?_ ?_ x hx
  · intro i x hx;exact hx i (Finset.mem_singleton_self _)
  · intro A B a b hd ha hb
    constructor <;> intro x hx
    · dsimp only
      rw [ha x (fun i hi=>hx i (Finset.mem_union_left _ hi)),
        hb x (fun i hi=>hx i (Finset.mem_union_right _ hi))];rfl
    · dsimp only
      rw [ha x (fun i hi=>hx i (Finset.mem_union_left _ hi)),
        hb x (fun i hi=>hx i (Finset.mem_union_right _ hi))];rfl
theorem a82 (h:RO S f) (x y:Fin n → Bool) (hx:∀ i ∈ S,x i=y i):f x=f y:=by
  apply h (fun S f=>∀ x y,(∀ i ∈ S,x i=y i) → f x=f y) ?_ ?_ x y hx
  · intro i x y hx;exact hx i (Finset.mem_singleton_self _)
  · intro A B a b hd ha hb
    constructor <;> intro x y hx <;> dsimp only <;>
      rw [ha x y (fun i hi=>hx i (Finset.mem_union_left _ hi)),
        hb x y (fun i hi=>hx i (Finset.mem_union_right _ hi))]
theorem a63 (h:RO S f) (x y:Fin n → Bool)
    (hxy:∀ i,x i=true → y i=true) (hf:f x=true):f y=true:=by
  apply h (fun _ f=>∀ x y,(∀ i,x i=true → y i=true) → f x=true → f y=true) ?_ ?_ x y hxy hf
  · intro i x y hxy hf;exact hxy i hf
  · intro A B a b hd ha hb
    constructor
    · intro x y hxy hf
      simp only [Bool.and_eq_true] at hf ⊢
      exact ⟨ha x y hxy hf.1,hb x y hxy hf.2⟩
    · intro x y hxy hf
      simp only [Bool.or_eq_true] at hf ⊢
      exact hf.elim (fun h=>Or.inl (ha x y hxy h)) (fun h=>Or.inr (hb x y hxy h))
theorem ro_split (h:RO S f) :
    (∃ i:Fin n,S={i}∧f=(fun x=>x i)) ∨
    ∃ A B a b,Disjoint A B∧S=A∪B∧RO A a∧RO B b ∧
      (f=(fun x=>a x && b x)∨f=(fun x=>a x || b x)):=by
  let Q:=fun S f=>RO S f ∧
    ((∃ i:Fin n,S={i}∧f=(fun x=>x i)) ∨
    ∃ A B a b,Disjoint A B∧S=A∪B∧RO A a∧RO B b ∧
      (f=(fun x=>a x && b x)∨f=(fun x=>a x || b x)))
  have hQ:Q S f:=h Q (fun i=>⟨a34 i,Or.inl ⟨i,rfl,rfl⟩⟩) (by
    intro A B a b hd ha hb
    constructor
    · exact ⟨ro_and hd ha.1 hb.1,Or.inr ⟨A,B,a,b,hd,rfl,ha.1,hb.1,Or.inl rfl⟩⟩
    · exact ⟨ro_or hd ha.1 hb.1,Or.inr ⟨A,B,a,b,hd,rfl,ha.1,hb.1,Or.inr rfl⟩⟩)
  exact hQ.2
def pair (i j:Fin n):Fin n → Bool:=fun k=>decide (k=i∨k=j)
def single (i:Fin n):Fin n → Bool:=fun k=>decide (k=i)
theorem a54 (i j:Fin n):pair i j=pair j i:=by funext k;simp [pair,or_comm]
theorem a66 (h:RO S f) (i j:Fin n) (hi:i ∉ S) (hj:j ∉ S):f (pair i j)=false:=by
  apply a89 h
  intro k hk
  simp only [pair,decide_eq_false_iff_not,not_or]
  exact ⟨fun hki=>hi (hki ▸ hk),fun hkj=>hj (hkj ▸ hk)⟩
theorem a26 (h:RO S f) (i j:Fin n) (hj:j ∉ S) :
    f (pair i j)=f (single i):=by
  apply a82 h
  intro k hk
  have hkj:k≠j:=fun hkj=>hj (hkj ▸ hk)
  simp [pair,single,hkj]
theorem a45 (h:RO S f) (i j:Fin n) (hi:i ∉ S) :
    f (pair i j)=f (single j):=by rw [a54];exact a26 h j i hi
end L8.R012.ReadOncePath
namespace L8.R017
open L8.R012.TightReadOnce L8.R012.ReadOncePath
variable {n:ℕ}
def NoSingle (f:(Fin n → Bool) → Bool):Prop:=∀ i,f (single i)=false
def a17 (S:Finset (Fin n)) (f:(Fin n → Bool) → Bool):Prop :=
  ∀ i ∈ S,∃ j ∈ S,f (pair i j)=true
def a76 (S:Finset (Fin n)) (f:(Fin n → Bool) → Bool):Prop :=
  ∀ x,f x=true↔∃ i ∈ S,∃ j ∈ S,f (pair i j)=true∧x i=true∧x j=true
theorem a88 {i:Fin n} {x:Fin n → Bool} (hi:x i=true) :
    ∀ j,single i j=true → x j=true:=by
  intro j hj
  have:j=i:=by simpa [single] using hj
  simpa [this] using hi
theorem a75 {i j:Fin n} {x:Fin n → Bool} (hi:x i=true) (hj:x j=true) :
    ∀ t,pair i j t=true → x t=true:=by
  intro t ht
  have:t=i∨t=j:=by simpa [pair] using ht
  rcases this with rfl | rfl <;> assumption
theorem a42 {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (hf:RO S f) (x:Fin n → Bool) (hx:f x=true):∃ i ∈ S,x i=true:=by
  by_contra hn
  have hz:∀ i ∈ S,x i=false:=by
    intro i hi
    have h:x i≠true:=fun ht=>hn ⟨i,hi,ht⟩
    exact Bool.eq_false_iff.mpr h
  have h:=a89 hf x hz
  rw [hx] at h
  contradiction
theorem ro_all_singletons {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (hf:RO S f) (hs:∀ i ∈ S,f (single i)=true) (x:Fin n → Bool) :
    f x=true↔∃ i ∈ S,x i=true:=by
  constructor
  · exact a42 hf x
  · rintro ⟨i,hi,hx⟩
    exact a63 hf _ _ (a88 hx) (hs i hi)
theorem a21 {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b)
    (hc:a17 (A ∪ B) (fun x=>a x && b x)) :
    (∀ i ∈ A,a (single i)=true)∧(∀ j ∈ B,b (single j)=true):=by
  constructor
  · intro i hi
    obtain ⟨j,hj,hp⟩:=hc i (Finset.mem_union_left _ hi)
    have hia:i ∉ B:=Finset.disjoint_left.mp hd hi
    have hja:j ∉ A:=by
      intro hjA
      have hjB:j ∉ B:=Finset.disjoint_left.mp hd hjA
      have hz:=a66 hb i j hia hjB
      simp only [hz,Bool.and_false] at hp
      contradiction
    have hpA:a (pair i j)=true:=(by simpa only [Bool.and_eq_true] using hp:a (pair i j)=true∧b (pair i j)=true).1
    rwa [a26 ha i j hja] at hpA
  · intro i hi
    obtain ⟨j,hj,hp⟩:=hc i (Finset.mem_union_right _ hi)
    have hia:i ∉ A:=Finset.disjoint_right.mp hd hi
    have hja:j ∉ B:=by
      intro hjB
      have hjA:j ∉ A:=Finset.disjoint_right.mp hd hjB
      have hz:=a66 ha i j hia hjA
      simp only [hz,Bool.false_and] at hp
      contradiction
    have hpB:b (pair i j)=true:=(by simpa only [Bool.and_eq_true] using hp:a (pair i j)=true∧b (pair i j)=true).2
    rwa [a26 hb i j hja] at hpB
theorem a51 {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b)
    (hs:NoSingle (fun x=>a x || b x))
    (hc:a17 (A ∪ B) (fun x=>a x || b x)):a17 A a:=by
  intro i hi
  obtain ⟨j,hj,hp⟩:=hc i (Finset.mem_union_left _ hi)
  have hia:i ∉ B:=Finset.disjoint_left.mp hd hi
  have hsA:∀ t,a (single t)=false:=fun t=>(Bool.or_eq_false_iff.mp (hs t)).1
  have hsB:∀ t,b (single t)=false:=fun t=>(Bool.or_eq_false_iff.mp (hs t)).2
  have hpA:a (pair i j)=true:=by
    have hp':a (pair i j)=true∨b (pair i j)=true:=by simpa only [Bool.or_eq_true] using hp
    rcases hp' with h | h
    · exact h
    · rw [a45 hb i j hia,hsB j] at h
      contradiction
  have hjA:j ∈ A:=by
    by_contra hjA
    rw [a26 ha i j hjA,hsA i] at hpA
    contradiction
  exact ⟨j,hjA,hpA⟩
theorem a43 {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (hf:RO S f) (hs:NoSingle f) (hc:a17 S f):a76 S f:=by
  let Q:=fun (S:Finset (Fin n)) (f:(Fin n → Bool) → Bool)=>RO S f∧(NoSingle f → a17 S f → a76 S f)
  have hQ:Q S f:=hf Q (by
    intro i
    refine ⟨a34 i,?_⟩
    intro hs hc
    have h:=hs i
    simp [single] at h) (by
    intro A B a b hd ha hb
    constructor
    · refine ⟨ro_and hd ha.1 hb.1,?_⟩
      intro hs hc x
      constructor
      · intro hx
        obtain ⟨hi,hj⟩:=a21 hd ha.1 hb.1 hc
        obtain ⟨i,hiA,hxi⟩:=a42 ha.1 x (by simpa only [Bool.and_eq_true] using hx:a x=true∧b x=true).1
        obtain ⟨j,hjB,hxj⟩:=a42 hb.1 x (by simpa only [Bool.and_eq_true] using hx:a x=true∧b x=true).2
        refine ⟨i,Finset.mem_union_left _ hiA,j,Finset.mem_union_right _ hjB,?_,hxi,hxj⟩
        have hjA:j ∉ A:=Finset.disjoint_right.mp hd hjB
        have hiB:i ∉ B:=Finset.disjoint_left.mp hd hiA
        dsimp only
        rw [a26 ha.1 i j hjA,a45 hb.1 i j hiB,hi i hiA,hj j hjB]
        rfl
      · rintro ⟨i,hi,j,hj,hp,hxi,hxj⟩
        exact a63 (ro_and hd ha.1 hb.1) _ _ (a75 hxi hxj) hp
    · refine ⟨ro_or hd ha.1 hb.1,?_⟩
      intro hs hc x
      have hsA:NoSingle a:=fun t=>(Bool.or_eq_false_iff.mp (hs t)).1
      have hsB:NoSingle b:=fun t=>(Bool.or_eq_false_iff.mp (hs t)).2
      have hcA:=a51 hd ha.1 hb.1 hs hc
      have hcB:a17 B b:=by
        have hs':NoSingle (fun x=>b x || a x):=by simpa only [Bool.or_comm] using hs
        have hc':a17 (B ∪ A) (fun x=>b x || a x):=by
          simpa only [Finset.union_comm,Bool.or_comm] using hc
        exact a51 hd.symm hb.1 ha.1 hs' hc'
      constructor
      · intro hx
        have hx':a x=true∨b x=true:=by simpa only [Bool.or_eq_true] using hx
        rcases hx' with h | h
        · obtain ⟨i,hi,j,hj,hp,hxi,hxj⟩:=(ha.2 hsA hcA x).mp h
          refine ⟨i,Finset.mem_union_left _ hi,j,Finset.mem_union_left _ hj,?_,hxi,hxj⟩
          simp only [hp,Bool.true_or]
        · obtain ⟨i,hi,j,hj,hp,hxi,hxj⟩:=(hb.2 hsB hcB x).mp h
          refine ⟨i,Finset.mem_union_right _ hi,j,Finset.mem_union_right _ hj,?_,hxi,hxj⟩
          simp only [hp,Bool.or_true]
      · rintro ⟨i,hi,j,hj,hp,hxi,hxj⟩
        exact a63 (ro_or hd ha.1 hb.1) _ _ (a75 hxi hxj) hp)
  exact hQ.2 hs hc
end L8.R017
namespace L8.R017
open L8.R012.TightReadOnce L8.R012.ReadOncePath
variable {n:ℕ}
theorem a4 {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b)
    (hs:NoSingle (fun x=>a x || b x))
    {i j:Fin n} (hi:i ∈ A) (hp:(a (pair i j) || b (pair i j))=true) :
    j ∈ A∧a (pair i j)=true:=by
  have hiB:i ∉ B:=Finset.disjoint_left.mp hd hi
  have hsA:∀ t,a (single t)=false:=fun t=>(Bool.or_eq_false_iff.mp (hs t)).1
  have hsB:∀ t,b (single t)=false:=fun t=>(Bool.or_eq_false_iff.mp (hs t)).2
  have hpA:a (pair i j)=true:=by
    rcases Bool.or_eq_true_iff.mp hp with h | h
    · exact h
    · rw [a45 hb i j hiB,hsB j] at h
      contradiction
  refine ⟨?_,hpA⟩
  by_contra hjA
  rw [a26 ha i j hjA,hsA i] at hpA
  contradiction
theorem a29 {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b)
    (hc:a17 (A ∪ B) (fun x=>a x && b x))
    {i j:Fin n} (hi:i ∈ A) (hj:j ∈ B) :
    (a (pair i j) && b (pair i j))=true:=by
  obtain ⟨hsA,hsB⟩:=a21 hd ha hb hc
  have hiB:i ∉ B:=Finset.disjoint_left.mp hd hi
  have hjA:j ∉ A:=Finset.disjoint_right.mp hd hj
  rw [a26 ha i j hjA,a45 hb i j hiB,hsA i hi,hsB j hj]
  rfl
theorem a0 {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (hb:RO B b)
    {i j:Fin n} (hi:i ∈ A) (hp:(a (pair i j) && b (pair i j))=true) :
    j ∈ B:=by
  by_contra hjB
  have hiB:i ∉ B:=Finset.disjoint_left.mp hd hi
  rw [a66 hb i j hiB hjB,Bool.and_false] at hp
  contradiction
def Matched (mate:Fin n → Fin n) (color:Fin n → Bool)
    (S:Finset (Fin n)) (f:(Fin n → Bool) → Bool):Prop :=
  NoSingle f ∧
  (∀ i ∈ S,mate i ∈ S) ∧
  (∀ i ∈ S,f (pair i (mate i))=true) ∧
  (∀ i j,color i≠color j → j≠mate i → f (pair i j)=false)
theorem a23 {mate:Fin n → Fin n} {color:Fin n → Bool}
    {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool} (h:Matched mate color S f) :
    a17 S f:=fun i hi=>⟨mate i,h.2.1 i hi,h.2.2.1 i hi⟩
theorem a24 {mate:Fin n → Fin n} {color:Fin n → Bool}
    {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b)
    (hm:Matched mate color (A ∪ B) (fun x=>a x || b x)) :
    Matched mate color A a:=by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact (Bool.or_eq_false_iff.mp (hm.1 i)).1
  · intro i hi
    exact (a4 hd ha hb hm.1 hi (hm.2.2.1 i (Finset.mem_union_left _ hi))).1
  · intro i hi
    exact (a4 hd ha hb hm.1 hi (hm.2.2.1 i (Finset.mem_union_left _ hi))).2
  · intro i j hc hj
    exact (Bool.or_eq_false_iff.mp (hm.2.2.2 i j hc hj)).1
theorem a35 {mate:Fin n → Fin n} {color:Fin n → Bool}
    {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b)
    (hm:Matched mate color (A ∪ B) (fun x=>a x || b x)) :
    Matched mate color B b:=by
  have h:Matched mate color (B ∪ A) (fun x=>b x || a x):=by
    simpa only [Finset.union_comm,Bool.or_comm] using hm
  exact a24 hd.symm hb ha h
theorem a13 {mate:Fin n → Fin n} {color:Fin n → Bool}
    (hmi:Function.Involutive mate) (hcol:∀ i,color (mate i)≠color i)
    {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b)
    (hm:Matched mate color (A ∪ B) (fun x=>a x && b x)) :
    ∀ i ∈ A,∀ j ∈ A,color i=color j → i=j:=by
  intro i hi j hj hij
  have hmj:mate j ∈ B:=a0 hd hb hj
    (hm.2.2.1 j (Finset.mem_union_left _ hj))
  have ht:(a (pair i (mate j)) && b (pair i (mate j)))=true :=
    a29 hd ha hb (a23 hm) hi hmj
  have hcm:color i≠color (mate j):=by
    intro h
    exact hcol j (h.symm.trans hij)
  have hmate:mate j=mate i:=by
    by_contra hne
    have hf:=hm.2.2.2 i (mate j) hcm hne
    dsimp only at hf
    rw [hf] at ht
    contradiction
  exact (hmi.injective hmate).symm
def a31 (color:Fin n → Bool) (S:Finset (Fin n))
    (f:(Fin n → Bool) → Bool):Prop :=
  ∀ i ∈ S,∀ j ∈ S,∀ l ∈ S,color i=color j → color i=color l →
    f (pair i j)=true → f (pair i l)=true → j=l
theorem a22 {mate:Fin n → Fin n} {color:Fin n → Bool}
    (hmi:Function.Involutive mate) (hcol:∀ i,color (mate i)≠color i)
    {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (hf:RO S f) (hm:Matched mate color S f):a31 color S f:=by
  let Q:=fun (S:Finset (Fin n)) (f:(Fin n → Bool) → Bool) =>
    RO S f∧(Matched mate color S f → a31 color S f)
  have hQ:Q S f:=hf Q (by
    intro i
    refine ⟨a34 i,?_⟩
    intro hm
    have hs:=hm.1 i
    simp [single] at hs) (by
    intro A B a b hd ha hb
    constructor
    · refine ⟨ro_and hd ha.1 hb.1,?_⟩
      intro hm i hi j hj l hl hij hil hpj hpl
      have hinjA:=a13 hmi hcol hd ha.1 hb.1 hm
      have hm':Matched mate color (B ∪ A) (fun x=>b x && a x):=by
        simpa only [Finset.union_comm,Bool.and_comm] using hm
      have hinjB:=a13 hmi hcol hd.symm hb.1 ha.1 hm'
      rcases Finset.mem_union.mp hi with hi | hi
      · have hjB:=a0 hd hb.1 hi hpj
        have hlB:=a0 hd hb.1 hi hpl
        exact hinjB j hjB l hlB (hij.symm.trans hil)
      · have hpj':(b (pair i j) && a (pair i j))=true:=by simpa only [Bool.and_comm] using hpj
        have hpl':(b (pair i l) && a (pair i l))=true:=by simpa only [Bool.and_comm] using hpl
        have hjA:=a0 hd.symm ha.1 hi hpj'
        have hlA:=a0 hd.symm ha.1 hi hpl'
        exact hinjA j hjA l hlA (hij.symm.trans hil)
    · refine ⟨ro_or hd ha.1 hb.1,?_⟩
      intro hm i hi j hj l hl hij hil hpj hpl
      rcases Finset.mem_union.mp hi with hi | hi
      · obtain ⟨hjA,hpjA⟩:=a4 hd ha.1 hb.1 hm.1 hi hpj
        obtain ⟨hlA,hplA⟩:=a4 hd ha.1 hb.1 hm.1 hi hpl
        exact ha.2 (a24 hd ha.1 hb.1 hm) i hi j hjA l hlA hij hil hpjA hplA
      · have hm':Matched mate color (B ∪ A) (fun x=>b x || a x):=by
          simpa only [Finset.union_comm,Bool.or_comm] using hm
        have hpj':(b (pair i j) || a (pair i j))=true:=by simpa only [Bool.or_comm] using hpj
        have hpl':(b (pair i l) || a (pair i l))=true:=by simpa only [Bool.or_comm] using hpl
        obtain ⟨hjB,hpjB⟩:=a4 hd.symm hb.1 ha.1 hm'.1 hi hpj'
        obtain ⟨hlB,hplB⟩:=a4 hd.symm hb.1 ha.1 hm'.1 hi hpl'
        exact hb.2 (a35 hd ha.1 hb.1 hm) i hi j hjB l hlB hij hil hpjB hplB)
  exact hQ.2 hm
end L8.R017
namespace L8.R017
open L8.R012.TightReadOnce L8.R012.ReadOncePath
variable {n:ℕ}
theorem a11 {mate:Fin n → Fin n} {color:Fin n → Bool}
    {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (hf:RO S f) (hm:Matched mate color S f) :
    ∀ i ∈ S,∀ j ∈ S,f (pair i j)=true → f (pair (mate i) (mate j))=true:=by
  let Q:=fun (S:Finset (Fin n)) (f:(Fin n → Bool) → Bool) =>
    RO S f∧(Matched mate color S f →
      ∀ i ∈ S,∀ j ∈ S,f (pair i j)=true → f (pair (mate i) (mate j))=true)
  have hQ:Q S f:=hf Q (by
    intro i
    refine ⟨a34 i,?_⟩
    intro hm
    have hs:=hm.1 i
    simp [single] at hs) (by
    intro A B a b hd ha hb
    constructor
    · refine ⟨ro_and hd ha.1 hb.1,?_⟩
      intro hm i hi j hj hp
      have hm':Matched mate color (B ∪ A) (fun x=>b x && a x):=by
        simpa only [Finset.union_comm,Bool.and_comm] using hm
      rcases Finset.mem_union.mp hi with hi | hi
      · have hjB:=a0 hd hb.1 hi hp
        have hmiB:=a0 hd hb.1 hi (hm.2.2.1 i (Finset.mem_union_left _ hi))
        have hmjA:=a0 hd.symm ha.1 hjB
          (hm'.2.2.1 j (Finset.mem_union_left _ hjB))
        have h:=a29 hd.symm hb.1 ha.1 (a23 hm') hmiB hmjA
        simpa only [Bool.and_comm] using h
      · have hp':(b (pair i j) && a (pair i j))=true:=by
          simpa only [Bool.and_comm] using hp
        have hjA:=a0 hd.symm ha.1 hi hp'
        have hmiA:=a0 hd.symm ha.1 hi
          (hm'.2.2.1 i (Finset.mem_union_left _ hi))
        have hmjB:=a0 hd hb.1 hjA (hm.2.2.1 j (Finset.mem_union_left _ hjA))
        exact a29 hd ha.1 hb.1 (a23 hm) hmiA hmjB
    · refine ⟨ro_or hd ha.1 hb.1,?_⟩
      intro hm i hi j hj hp
      rcases Finset.mem_union.mp hi with hi | hi
      · obtain ⟨hjA,hpA⟩:=a4 hd ha.1 hb.1 hm.1 hi hp
        have h:=ha.2 (a24 hd ha.1 hb.1 hm) i hi j hjA hpA
        dsimp only
        rw [h,Bool.true_or]
      · have hm':Matched mate color (B ∪ A) (fun x=>b x || a x):=by
          simpa only [Finset.union_comm,Bool.or_comm] using hm
        have hp':(b (pair i j) || a (pair i j))=true:=by
          simpa only [Bool.or_comm] using hp
        obtain ⟨hjB,hpB⟩:=a4 hd.symm hb.1 ha.1 hm'.1 hi hp'
        have h:=hb.2 (a35 hd ha.1 hb.1 hm) i hi j hjB hpB
        dsimp only
        rw [h,Bool.or_true])
  exact hQ.2 hm
theorem matched_mirror {mate:Fin n → Fin n} {color:Fin n → Bool}
    (hmi:Function.Involutive mate)
    {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (hf:RO S f) (hm:Matched mate color S f)
    {i j:Fin n} (hi:i ∈ S) (hj:j ∈ S) :
    f (pair i j)=f (pair (mate i) (mate j)):=by
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact a11 hf hm i hi j hj
  · intro h
    have h':=a11 hf hm (mate i) (hm.2.1 i hi) (mate j) (hm.2.1 j hj) h
    simpa only [hmi i,hmi j] using h'
end L8.R017
namespace L8.R017
variable {α : Type*}
theorem a44 (R : α → α → Prop)
    (hs:∀ {a b},R a b → R b a) (hi:∀ a,¬ R a a)
    (hu:∀ a b c,R a b → R a c → b=c) :
    ∃ p:Equiv.Perm α,Function.Involutive p ∧
      (∀ a b,R a b↔p a=b∧b≠a) ∧
      (∀ q:Equiv.Perm α,(∀ a b,R a b↔q a=b∧b≠a) → q=p):=by
  classical
  let p : α → α := fun a=>if h:∃ b,R a b then Classical.choose h else a
  have hpR:∀ a b,R a b → p a=b:=by
    intro a b h
    have he:∃ b,R a b:=⟨b,h⟩
    dsimp only [p]
    rw [dite_eq_left he]
    exact hu a _ b (Classical.choose_spec he) h
  have hp:∀ a,p a=a∨R a (p a):=by
    intro a
    by_cases he:∃ b,R a b
    · right
      dsimp only [p]
      rw [dite_eq_left he]
      exact Classical.choose_spec he
    · left
      simp [p,he]
  have hpi:Function.Involutive p:=by
    intro a
    rcases hp a with h | h
    · rw [h,h]
    · exact hpR _ _ (hs h)
  let e:Equiv.Perm α := hpi.toPerm p
  have heval:∀ a,e a=p a:=fun _=>rfl
  have hiff:∀ a b,R a b↔e a=b∧b≠a:=by
    intro a b
    constructor
    · intro h
      refine ⟨hpR a b h,?_⟩
      intro hab
      exact hi a (hab ▸ h)
    · rintro ⟨hab,hn⟩
      rcases hp a with h | h
      · exact False.elim (hn (hab.symm.trans h))
      · exact hab ▸ h
  refine ⟨e,hpi,hiff,?_⟩
  intro q hq
  apply Equiv.ext
  intro a
  by_cases h:p a=a
  · by_cases hqa:q a=a
    · exact hqa.trans h.symm
    · have hr:=(hq a (q a)).2 ⟨rfl,hqa⟩
      have he:=hpR a (q a) hr
      exact False.elim (hqa (he.symm.trans h))
  · have hr:=(hiff a (e a)).2 ⟨rfl,h⟩
    exact (hq a (e a)).1 hr |>.1
theorem a19 {R : α → α → Prop} {p:Equiv.Perm α}
    (hp:∀ a b,R a b↔p a=b∧b≠a)
    (σ : α → α) (hσ : Function.Involutive σ)
    (hR:∀ a b,R a b → R (σ a) (σ b)) :
    ∀ a,p (σ a) = σ (p a):=by
  intro a
  by_cases he:p a=a
  · by_cases he':p (σ a) = σ a
    · rw [he,he']
    · have h:=hR (σ a) (p (σ a)) ((hp _ _).2 ⟨rfl,he'⟩)
      rw [hσ a] at h
      obtain ⟨hpa,hne⟩:=(hp _ _).1 h
      exact False.elim (hne (hpa.symm.trans he))
  · have h:=hR a (p a) ((hp _ _).2 ⟨rfl,he⟩)
    exact ((hp _ _).1 h).1
end L8.R017
namespace L8.R017
open L8.R012.TightReadOnce L8.R012.ReadOncePath
variable {n:ℕ}
theorem a48:∀ a b c d:Bool,a≠c → b≠d → c=d → a=b:=by decide
theorem matched_involution_normal_form {mate:Fin n → Fin n} {color:Fin n → Bool}
    (hmi:Function.Involutive mate) (hcol:∀ i,color (mate i)≠color i)
    {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (hf:RO S f) (hm:Matched mate color S f) :
    ∃ p:Equiv.Perm (Fin n),Function.Involutive p ∧
      (∀ i,color (p i)=color i) ∧
      (∀ i,p (mate i)=mate (p i)) ∧
      (∀ i,i ∉ S → p i=i) ∧
      (∀ x,f x=true↔∃ i ∈ S,
        (x i=true∧x (mate i)=true) ∨
        (p i≠i∧x i=true∧x (p i)=true)) ∧
      (∀ i j,(i ∈ S∧j ∈ S∧color i=color j∧f (pair i j)=true) ↔
        p i=j∧j≠i):=by
  classical
  let R:Fin n → Fin n → Prop:=fun i j =>
    i ∈ S∧j ∈ S∧color i=color j∧f (pair i j)=true
  have hsym:∀ {i j},R i j → R j i:=by
    intro i j h
    refine ⟨h.2.1,h.1,h.2.2.1.symm,?_⟩
    rw [a54]
    exact h.2.2.2
  have hirr:∀ i,¬ R i i:=by
    intro i h
    have hp:pair i i=single i:=by funext j;simp [pair,single]
    have htrue:=h.2.2.2
    rw [hp,hm.1 i] at htrue
    contradiction
  have hunique:∀ i j l,R i j → R i l → j=l:=by
    intro i j l h1 h2
    exact a22 hmi hcol hf hm i h1.1 j h1.2.1 l h2.2.1
      h1.2.2.1 h2.2.2.1 h1.2.2.2 h2.2.2.2
  obtain ⟨p,hpi,hp,hpu⟩:=a44 R hsym hirr hunique
  have hcolor:∀ i,color (p i)=color i:=by
    intro i
    by_cases he:p i=i
    · rw [he]
    · exact ((hp i (p i)).2 ⟨rfl,he⟩).2.2.1.symm
  have hmirror:∀ i j,R i j → R (mate i) (mate j):=by
    intro i j h
    refine ⟨hm.2.1 i h.1,hm.2.1 j h.2.1,?_,?_⟩
    · exact a48 _ _ _ _ (hcol i) (hcol j) h.2.2.1
    · exact a11 hf hm i h.1 j h.2.1 h.2.2.2
  have hcomm:=a19 hp mate hmi hmirror
  have hout:∀ i,i ∉ S → p i=i:=by
    intro i hi
    by_contra he
    exact hi ((hp i (p i)).2 ⟨rfl,he⟩).1
  refine ⟨p,hpi,hcolor,hcomm,hout,?_,hp⟩
  intro x
  constructor
  · intro hfx
    obtain ⟨i,hi,j,hj,hpair,hxi,hxj⟩ :=
      (a43 hf hm.1 (a23 hm) x).1 hfx
    by_cases hc:color i=color j
    · have hrij:R i j:=⟨hi,hj,hc,hpair⟩
      obtain ⟨hpij,hji⟩:=(hp i j).1 hrij
      refine ⟨i,hi,Or.inr ⟨?_,hxi,?_⟩⟩
      · simpa only [hpij] using hji
      · simpa only [hpij] using hxj
    · have hjm:j=mate i:=by
        by_contra hne
        have hz:=hm.2.2.2 i j hc hne
        rw [hz] at hpair
        contradiction
      exact ⟨i,hi,Or.inl ⟨hxi,hjm ▸ hxj⟩⟩
  · rintro ⟨i,hi,h | h⟩
    · exact a63 hf _ _ (a75 h.1 h.2) (hm.2.2.1 i hi)
    · have hr:=(hp i (p i)).2 ⟨rfl,h.1⟩
      exact a63 hf _ _ (a75 h.2.1 h.2.2) hr.2.2.2
end L8.R017
namespace L8.R017.RowColumn
open L8.R012.TightReadOnce L8.R012.ReadOncePath
variable {k:ℕ}
abbrev row (i:Fin k):Fin (k+k):=Fin.castAdd k i
abbrev col (i:Fin k):Fin (k+k):=Fin.natAdd k i
def mate:Fin (k+k) → Fin (k+k):=Fin.append col row
def color:Fin (k+k) → Bool:=Fin.append (fun _=>false) (fun _=>true)
@[simp] theorem mate_row (i:Fin k):mate (row i)=col i:=Fin.append_left _ _ i
@[simp] theorem mate_col (i:Fin k):mate (col i)=row i:=Fin.append_right _ _ i
@[simp] theorem color_row (i:Fin k):color (row i)=false:=Fin.append_left _ _ i
@[simp] theorem color_col (i:Fin k):color (col i)=true:=Fin.append_right _ _ i
theorem a61:Function.Involutive (mate (k:=k)):=by
  intro i
  induction i using Fin.addCases with
  | left j=>exact (congrArg mate (mate_row j)).trans (mate_col j)
  | right j=>exact (congrArg mate (mate_col j)).trans (mate_row j)
theorem a86 (i:Fin (k+k)):color (mate i)≠color i:=by
  induction i using Fin.addCases with
  | left j=>change color (mate (row j))≠color (row j);rw [mate_row,color_col,color_row];decide
  | right j=>change color (mate (col j))≠color (col j);rw [mate_col,color_row,color_col];decide
theorem a10:Function.Injective (row (k:=k)):=Fin.castAdd_injective k k
theorem a14:Function.Injective (col (k:=k)):=Fin.natAdd_injective k k
@[simp] theorem row_eq_iff (i j:Fin k):row i=row j↔i=j:=a10.eq_iff
@[simp] theorem col_eq_iff (i j:Fin k):col i=col j↔i=j:=a14.eq_iff
theorem a92 (p:Equiv.Perm (Fin (k+k)))
    (hc:∀ i,color (p i)=color i) (i:Fin k):∃ j,p (row i)=row j:=by
  have hcolor:=hc (row i)
  generalize he:p (row i)=v at *
  induction v using Fin.addCases with
  | left j=>exact ⟨j,rfl⟩
  | right j =>
    rw [color_row] at hcolor
    change color (col j)=false at hcolor
    rw [color_col] at hcolor
    contradiction
def a5 (p:Equiv.Perm (Fin k)) (x y:Fin k → Bool):Bool :=
  decide (∃ i:Fin k,
    (x i=true∧y i=true) ∨
    (p i≠i∧((x i=true∧x (p i)=true) ∨
      (y i=true∧y (p i)=true))))
theorem a32 (f:(Fin (k+k) → Bool) → Bool)
    (hf:RO Finset.univ f) (hm:L8.R017.Matched mate color Finset.univ f) :
    ∃ p:Equiv.Perm (Fin k),Function.Involutive p ∧
      ∀ x y,f (Fin.append x y)=a5 p x y:=by
  classical
  obtain ⟨p,hpi,hcol,hcomm,hout,hfn,hedge⟩ :=
    L8.R017.matched_involution_normal_form a61 a86 hf hm
  choose q hq using a92 p hcol
  have hqi:Function.Involutive q:=by
    intro i
    apply a10
    rw [← hq (q i),← hq i,hpi (row i)]
  let e:Equiv.Perm (Fin k):=hqi.toPerm q
  have hp_row:∀ i,p (row i)=row (e i):=hq
  have hp_col:∀ i,p (col i)=col (e i):=by
    intro i
    rw [← mate_row i,hcomm,hp_row,mate_row]
  have hnrow:∀ i,p (row i)≠row i↔e i≠i:=by
    intro i
    rw [hp_row]
    exact not_congr (a10.eq_iff)
  have hncol:∀ i,p (col i)≠col i↔e i≠i:=by
    intro i
    rw [hp_col]
    exact not_congr (a14.eq_iff)
  refine ⟨e,hqi,?_⟩
  intro x y
  apply Bool.eq_iff_iff.mpr
  rw [hfn]
  simp only [a5,decide_eq_true_eq]
  constructor
  · rintro ⟨v,hv,h⟩
    induction v using Fin.addCases with
    | left i =>
      rcases h with h | ⟨hn,h1,h2⟩
      · refine ⟨i,Or.inl ?_⟩
        simpa only [mate_row,Fin.append_left,Fin.append_right] using h
      · refine ⟨i,Or.inr ⟨(hnrow i).mp hn,Or.inl ⟨?_,?_⟩⟩⟩
        · simpa only [Fin.append_left] using h1
        · simpa only [hp_row,Fin.append_left] using h2
    | right i =>
      rcases h with h | ⟨hn,h1,h2⟩
      · refine ⟨i,Or.inl ?_⟩
        simpa only [mate_col,Fin.append_left,Fin.append_right] using h.symm
      · refine ⟨i,Or.inr ⟨(hncol i).mp hn,Or.inr ⟨?_,?_⟩⟩⟩
        · simpa only [Fin.append_right] using h1
        · simpa only [hp_col,Fin.append_right] using h2
  · rintro ⟨i,h | ⟨hn,h | h⟩⟩
    · refine ⟨row i,Finset.mem_univ _,Or.inl ?_⟩
      simpa only [mate_row,Fin.append_left,Fin.append_right] using h
    · refine ⟨row i,Finset.mem_univ _,Or.inr ⟨(hnrow i).mpr hn,?_,?_⟩⟩
      · simpa only [Fin.append_left] using h.1
      · simpa only [hp_row,Fin.append_left] using h.2
    · refine ⟨col i,Finset.mem_univ _,Or.inr ⟨(hncol i).mpr hn,?_,?_⟩⟩
      · simpa only [Fin.append_right] using h.1
      · simpa only [hp_col,Fin.append_right] using h.2
theorem a16 (p:Equiv.Perm (Fin k)) (hp:Function.Involutive p)
    (i j:Fin k) :
    a5 p (pair i j) (fun _=>false)=true↔p i=j∧j≠i:=by
  simp only [a5,decide_eq_true_eq,Bool.false_eq_true,and_false,or_false,false_or,
    pair]
  constructor
  · rintro ⟨a,hn,ha,hpa⟩
    have ha':a=i∨a=j:=by simpa using ha
    have hpa':p a=i∨p a=j:=by simpa using hpa
    rcases ha' with hai | haj
    · subst a
      rcases hpa' with h | h
      · exact False.elim (hn h)
      · exact ⟨h,fun hji=>hn (h.trans hji)⟩
    · subst a
      rcases hpa' with h | h
      · have hij:p i=j:=by rw [← h,hp j]
        exact ⟨hij,fun hji=>hn (h.trans hji.symm)⟩
      · exact False.elim (hn h)
  · rintro ⟨hij,hji⟩
    refine ⟨i,?_,?_,?_⟩
    · exact fun h=>hji (hij.symm.trans h)
    · simp
    · simp [hij]
theorem a38 (p q:Equiv.Perm (Fin k))
    (hp:Function.Involutive p) (hq:Function.Involutive q)
    (he:∀ x y,a5 p x y=a5 q x y):p=q:=by
  have hr:∀ i j,(p i=j∧j≠i)↔(q i=j∧j≠i):=by
    intro i j
    rw [← a16 p hp i j,← a16 q hq i j,he]
  apply Equiv.ext
  intro i
  by_cases hn:p i=i
  · by_cases hnq:q i=i
    · exact hn.trans hnq.symm
    · have h:=(hr i (q i)).2 ⟨rfl,hnq⟩
      exact False.elim (hnq (h.1.symm.trans hn))
  · exact ((hr i (p i)).1 ⟨rfl,hn⟩).1.symm
theorem a15 (f:(Fin (k+k) → Bool) → Bool)
    (hf:RO Finset.univ f) (hm:L8.R017.Matched mate color Finset.univ f) :
    ∃! p:Equiv.Perm (Fin k),Function.Involutive p ∧
      ∀ x y,f (Fin.append x y)=a5 p x y:=by
  obtain ⟨p,hp,he⟩:=a32 f hf hm
  refine ⟨p,⟨hp,he⟩,?_⟩
  intro q hq
  apply a38 q p hq.1 hp
  intro x y
  exact (hq.2 x y).symm.trans (he x y)
end L8.R017.RowColumn
namespace L8.R017.RowColumn
open L8.R012.TightReadOnce L8.R012.ReadOncePath
variable {k:ℕ}
theorem a55 (hk:2 ≤ k) (i:Fin k):∃ j:Fin k,j≠i:=by
  let z:Fin k:=⟨0,by omega⟩
  let o:Fin k:=⟨1,by omega⟩
  by_cases hi:i=z
  · refine ⟨o,?_⟩
    intro h
    have hv:=congrArg Fin.val (h.trans hi)
    change 1=0 at hv
    omega
  · exact ⟨z,Ne.symm hi⟩
theorem a36 (hk:2 ≤ k) (f:(Fin (k+k) → Bool) → Bool)
    (hmono:∀ x y,(∀ i,x i=true → y i=true) → f x=true → f y=true)
    (hrep:∀ i j:Fin k,f (pair (row i) (col j))=decide (i=j)) :
    L8.R017.Matched mate color Finset.univ f:=by
  have hs:L8.R017.NoSingle f:=by
    intro v
    apply Bool.eq_false_iff.mpr
    intro htrue
    induction v using Fin.addCases with
    | left i =>
      obtain ⟨j,hji⟩:=a55 hk i
      have hx:=hmono (single (row i)) (pair (row i) (col j)) (by
        intro t ht
        have he:t=row i:=by simpa [single] using ht
        simp [pair,he]) htrue
      rw [hrep,decide_eq_false (Ne.symm hji)] at hx
      contradiction
    | right i =>
      obtain ⟨j,hji⟩:=a55 hk i
      have hx:=hmono (single (col i)) (pair (row j) (col i)) (by
        intro t ht
        have he:t=col i:=by simpa [single] using ht
        simp [pair,he]) htrue
      rw [hrep,decide_eq_false hji] at hx
      contradiction
  refine ⟨hs,by simp,?_,?_⟩
  · intro v hv
    induction v using Fin.addCases with
    | left i =>
      change f (pair (row i) (mate (row i)))=true
      rw [mate_row,hrep]
      simp
    | right i =>
      change f (pair (col i) (mate (col i)))=true
      rw [mate_col,a54,hrep]
      simp
  · intro v w hc hne
    induction v using Fin.addCases with
    | left i =>
      induction w using Fin.addCases with
      | left j=>exact False.elim (hc ((color_row i).trans (color_row j).symm))
      | right j =>
        change col j≠mate (row i) at hne
        rw [mate_row] at hne
        have hij:i≠j:=fun h=>hne (congrArg col h.symm)
        rw [hrep,decide_eq_false hij]
    | right i =>
      induction w using Fin.addCases with
      | left j =>
        change row j≠mate (col i) at hne
        rw [mate_col] at hne
        have hji:j≠i:=fun h=>hne (congrArg row h)
        rw [a54,hrep,decide_eq_false hji]
      | right j=>exact False.elim (hc ((color_col i).trans (color_col j).symm))
theorem a25 (hk:2 ≤ k) (f:(Fin (k+k) → Bool) → Bool)
    (hf:RO Finset.univ f)
    (hrep:∀ i j:Fin k,f (pair (row i) (col j))=decide (i=j)) :
    ∃! p:Equiv.Perm (Fin k),Function.Involutive p ∧
      ∀ x y,f (Fin.append x y)=a5 p x y:=by
  exact a15 f hf (a36 hk f (a63 hf) hrep)
end L8.R017.RowColumn
namespace L8.R017.CircuitForward
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open L8.R012.TightReadOnce L8.R012.ReadOncePath
open L8.R017.RowColumn
theorem a67 (g:Gate) (hg:g.op=GateOp.and∨g.op=GateOp.or)
    (w w':List Bool)
    (h:∀ i ∈ g.inputs,w.getD i false=true → w'.getD i false=true)
    (he:g.op.eval (g.inputs.map fun i=>w.getD i false)=true) :
    g.op.eval (g.inputs.map fun i=>w'.getD i false)=true:=by
  rcases hg with hg | hg <;> rw [hg] at he ⊢ <;> simp [GateOp.eval] at he ⊢
  · intro i hi
    exact h i hi (he i hi)
  · obtain ⟨i,hi,hv⟩:=he
    exact ⟨i,hi,h i hi hv⟩
theorem a64 (gs:List Gate)
    (hm:∀ g ∈ gs,g.op=GateOp.and∨g.op=GateOp.or) :
    ∀ w w':List Bool,w.length=w'.length →
    (∀ i,w.getD i false=true → w'.getD i false=true) →
    ∀ i,(a3 gs w).getD i false=true → (a3 gs w').getD i false=true:=by
  induction gs with
  | nil=>intro w w' hl h;exact h
  | cons g gs ih =>
    intro w w' hl h i hi
    apply ih (fun g' hg'=>hm g' (List.mem_cons_of_mem _ hg'))
      (w++[g.op.eval (g.inputs.map fun a=>w.getD a false)])
      (w'++[g.op.eval (g.inputs.map fun a=>w'.getD a false)]) (by simp [hl]) ?_ i hi
    intro j hj
    by_cases he:j=w.length
    · rw [he,a7] at hj
      rw [he,hl,a7]
      exact a67 g (hm g List.mem_cons_self) w w' (fun a _=>h a) hj
    · rw [a8 _ _ _ _ he] at hj
      rw [a8 _ _ _ _ (by omega)]
      exact h j hj
theorem a74 {n:ℕ} (C:Circuit) (hm:Monotone2 C)
    (x y:Fin n → Bool) (h:∀ i,x i=true → y i=true)
    (he:C.eval (List.ofFn x)=true):C.eval (List.ofFn y)=true:=by
  apply a64 C.gates (fun g hg=>(hm g hg).1)
    (List.ofFn x) (List.ofFn y) (by simp) ?_ C.output he
  intro j hj
  by_cases hjn:j < n
  · have hx:x ⟨j,hjn⟩=true:=by simpa [hjn] using hj
    simpa [hjn] using h ⟨j,hjn⟩ hx
  · rw [List.getD_eq_default _ _ (by simp;omega)] at hj
    contradiction
theorem a30 {k:ℕ} (i j:Fin k) :
    List.ofFn (pair (row i) (col j))=oneEach i j:=by
  have h:pair (row i) (col j) =
      Fin.append (single i) (single j):=by
    funext v
    induction v using Fin.addCases with
    | left t =>
      have hne:row t≠col j:=by
        intro h
        have hval:=congrArg (fun z:Fin (k+k)=>z.val) h
        change t.val=k+j.val at hval
        omega
      simp only [pair,single,Fin.append_left]
      simp only [hne,or_false]
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using a10.eq_iff)
    | right t =>
      have hne:col t≠row i:=by
        intro h
        have hval:=congrArg (fun z:Fin (k+k)=>z.val) h
        change k+t.val=i.val at hval
        omega
      simp only [pair,single,Fin.append_right]
      simp only [hne,false_or]
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using a14.eq_iff)
  rw [h,List.ofFn_fin_append]
  rfl
theorem a49 {k:ℕ} (hk:2 ≤ k) (C:Circuit)
    (hm:Monotone2 C) (hsize:C.size+1 ≤ 2*k)
    (hrep:Represents (fun i j:Fin k=>decide (i=j)) C) :
    RO Finset.univ (fun x:Fin (k+k) → Bool=>C.eval (List.ofFn x)):=by
  let f:(Fin (k+k) → Bool) → Bool:=fun x=>C.eval (List.ofFn x)
  have hrep':∀ i j:Fin k,f (pair (row i) (col j))=decide (i=j):=by
    intro i j
    exact (congrArg C.eval (a30 i j)).trans (hrep i j)
  have hm':=a36 hk f (a74 C hm) hrep'
  have hsens:∀ i ∈ (Finset.univ:Finset (Fin (k+k))),
      ∃ x y:Fin (k+k) → Bool,(∀ j,j≠i → x j=y j) ∧
        (C.wires (List.ofFn x)).getD C.output false ≠
          (C.wires (List.ofFn y)).getD C.output false:=by
    intro i hi
    refine ⟨pair i (mate i),single (mate i),?_,?_⟩
    · intro j hji
      simp [pair,single,hji]
    · change f (pair i (mate i))≠f (single (mate i))
      rw [hm'.2.2.1 i hi,hm'.1 (mate i)]
      decide
  have hvalid:C.output < (k+k)+C.gates.length:=by
    let z:Fin k:=⟨0,by omega⟩
    have ht:=hrep' z z
    have ht':(C.wires (List.ofFn (pair (row z) (col z)))).getD C.output false=true:=by
      change f (pair (row z) (col z))=true
      simpa only [decide_true] using ht
    by_contra hn
    have hl:(C.wires (List.ofFn (pair (row z) (col z)))).length=(k+k)+C.gates.length:=by
      rw [a91,a12]
      simp
    rw [List.getD_eq_default _ _ (by omega)] at ht'
    contradiction
  have hb:=a41 C (k+k) C.gates.length C.output le_rfl hvalid
    (fun g hg=>(hm g hg).2) Finset.univ hsens
  have hcard:(Finset.univ:Finset (Fin (k+k))).card=C.gates.length+1:=by
    simp only [Finset.card_univ,Fintype.card_fin] at hb ⊢
    change C.gates.length+1 ≤ 2*k at hsize
    omega
  exact a65 C (k+k) C.gates.length C.output le_rfl hvalid
    (fun g hg=>⟨by have h:=(hm g hg).1;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h;tauto,(hm g hg).2⟩)
    Finset.univ hcard hsens
theorem equality_circuit_classification {k:ℕ} (hk:2 ≤ k) (C:Circuit)
    (hm:Monotone2 C) (hsize:C.size+1 ≤ 2*k)
    (hrep:Represents (fun i j:Fin k=>decide (i=j)) C) :
    ∃! p:Equiv.Perm (Fin k),Function.Involutive p ∧
      ∀ x y,C.eval (List.ofFn x++List.ofFn y)=a5 p x y:=by
  have h:=a25 hk
    (fun x:Fin (k+k) → Bool=>C.eval (List.ofFn x))
    (a49 hk C hm hsize hrep) (by
      intro i j
      rw [a30]
      exact hrep i j)
  simpa only [List.ofFn_fin_append] using h
end L8.R017.CircuitForward
namespace L8.R017
 theorem official_forward:∀ (k:Nat),2 ≤ k → ∀ f:(Fin k → Bool) → (Fin k → Bool) → Bool,
  (∃ C:PEqualNP.CircuitLowerBounds.Circuit,PEqualNP.MetaComplexity.Monotone2 C∧C.size+1 ≤ 2*k ∧
    PEqualNP.Represents.Represents (fun i j:Fin k=>decide (i=j)) C ∧
    ∀ x y,f x y=C.eval (List.ofFn x++List.ofFn y)) →
  ∃! p:Equiv.Perm (Fin k),Function.Involutive p ∧
    ∀ x y,f x y=decide (∃ i:Fin k,
        (x i=true∧y i=true) ∨
        (p i≠i∧((x i=true∧x (p i)=true) ∨
          (y i=true∧y (p i)=true)))):=by
  intro k hk f h
  obtain ⟨C,hm,hs,hr,he⟩:=h
  obtain ⟨p,hp,hu⟩:=CircuitForward.equality_circuit_classification hk C hm hs hr
  refine ⟨p,⟨hp.1,?_⟩,?_⟩
  · intro x y
    exact (he x y).trans (hp.2 x y)
  · intro q hq
    apply hu q
    refine ⟨hq.1,?_⟩
    intro x y
    exact (he x y).symm.trans (hq.2 x y)
end L8.R017
namespace L8.R020.ROCompiler
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open L8.R012.TightReadOnce
variable {n:ℕ}
def GateOK (g:Gate):Prop :=
  (g.op=GateOp.and∨g.op=GateOp.or)∧g.inputs.length ≤ 2
def a50 (S:Finset (Fin n)) (f:(Fin n → Bool) → Bool):Prop :=
  ∀ m:ℕ,n ≤ m → ∃ (gs:List Gate) (out:ℕ),
    (∀ g ∈ gs,GateOK g)∧gs.length+1=S.card∧out < m+gs.length ∧
    ∀ w:List Bool,w.length=m →
      (a3 gs w).getD out false=f (fun i:Fin n=>w.getD i.val false)
theorem a69 (i:Fin n):a50 {i} (fun x=>x i):=by
  intro m hm
  refine ⟨[],i.val,?_,by simp,?_,?_⟩
  · simp
  · have:=i.isLt
    simp only [List.length_nil,Nat.add_zero]
    omega
  · intro w hw
    rfl
theorem a52 {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:a50 A a) (hb:a50 B b)
    (op:GateOp) (hop:op=GateOp.and∨op=GateOp.or) :
    a50 (A ∪ B) (fun x=>op.eval [a x,b x]):=by
  intro m hm
  obtain ⟨ga,oa,oka,lena,ra,eva⟩:=ha m hm
  obtain ⟨gb,ob,okb,lenb,rb,evb⟩:=hb (m+ga.length) (by omega)
  let M:=m+ga.length+gb.length
  refine ⟨ga++gb++[⟨op,[oa,ob]⟩],M,?_,?_,?_,?_⟩
  · intro g hg
    simp only [List.mem_append,List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · exact oka g hg
    · exact okb g hg
    · subst g
      exact ⟨hop,by simp⟩
  · rw [Finset.card_union_of_disjoint hd]
    simp only [List.length_append,List.length_singleton]
    omega
  · simp only [List.length_append,List.length_singleton]
    dsimp [M]
    omega
  · intro w hw
    rw [a18,a18]
    let wa:=a3 ga w
    let wb:=a3 gb wa
    have hwa:wa.length=m+ga.length:=by
      dsimp [wa]
      rw [a12,hw]
    have hwb:wb.length=M:=by
      dsimp [wb]
      rw [a12,hwa]
    have eqa:wb.getD oa false=a (fun i:Fin n=>w.getD i.val false):=by
      dsimp [wb]
      rw [a28 gb wa oa (by omega)]
      exact eva w hw
    have eqb:wb.getD ob false=b (fun i:Fin n=>w.getD i.val false):=by
      dsimp [wb]
      rw [evb wa hwa]
      congr 1
      funext i
      exact a28 ga w i.val (by have:=i.isLt;omega)
    change (a3 [⟨op,[oa,ob]⟩] wb).getD M false=_
    change (wb++[op.eval [wb.getD oa false,wb.getD ob false]]).getD M false=_
    rw [← hwb,a7,eqa,eqb]
theorem a77 {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (h:RO S f):a50 S f:=by
  apply h a50 a69
  intro A B a b hd ha hb
  constructor
  · simpa only [GateOp.eval,List.all_cons,List.all_nil,Bool.and_true,id_eq]
      using a52 hd ha hb GateOp.and (Or.inl rfl)
  · simpa only [GateOp.eval,List.any_cons,List.any_nil,Bool.or_false,id_eq]
      using a52 hd ha hb GateOp.or (Or.inr rfl)
theorem a83 {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (h:RO S f) :
    ∃ C:Circuit,Monotone2 C∧C.size+1=S.card∧C.output < n+C.size ∧
      ∀ x:Fin n → Bool,C.eval (List.ofFn x)=f x:=by
  obtain ⟨gs,out,hok,hlen,hout,heval⟩:=a77 h n (le_refl n)
  refine ⟨⟨gs,out⟩,?_,hlen,hout,?_⟩
  · intro g hg
    obtain ⟨ho,hl⟩:=hok g hg
    exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ho,hl⟩
  · intro x
    change (a3 gs (List.ofFn x)).getD out false=f x
    rw [heval (List.ofFn x) (by simp)]
    congr 1
    funext i
    simp
theorem ro_circuit_exists {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (h:RO S f) :
    ∃ C:Circuit,Monotone2 C∧C.size+1=S.card ∧
      ∀ x:Fin n → Bool,C.eval (List.ofFn x)=f x:=by
  obtain ⟨C,hC,hsize,_,heval⟩:=a83 h
  exact ⟨C,hC,hsize,heval⟩
end L8.R020.ROCompiler
namespace L8.R019.InvolutionRO
open L8.R012.TightReadOnce L8.R012.ReadOncePath L8.R017.RowColumn
variable {k:ℕ}
theorem a33 (i j:Fin k):row i≠col j:=by
  intro h
  have e:=congrArg (fun z:Fin (k+k)=>z.val) h
  change i.val=k+j.val at e
  omega
theorem a57 (i j:Fin k):col i≠row j:=(a33 j i).symm
def supp (S:Finset (Fin k)):Finset (Fin (k+k)):=S.image row ∪ S.image col
def clause (p:Equiv.Perm (Fin k)) (i:Fin k) (x:Fin (k+k) → Bool):Prop :=
  (x (row i)=true∧x (col i)=true) ∨
  (p i≠i∧((x (row i)=true∧x (row (p i))=true) ∨
    (x (col i)=true∧x (col (p i))=true)))
noncomputable def evalOn (p:Equiv.Perm (Fin k)) (S:Finset (Fin k))
    (x:Fin (k+k) → Bool):Bool:=by
  classical
  exact decide (∃ i ∈ S,clause p i x)
theorem a81 (S T:Finset (Fin k)):supp (S ∪ T)=supp S ∪ supp T:=by
  classical
  ext i
  simp only [supp,Finset.mem_union,Finset.mem_image]
  aesop
theorem a68 {S T:Finset (Fin k)} (hd:Disjoint S T) :
    Disjoint (supp S) (supp T):=by
  classical
  rw [Finset.disjoint_left] at hd ⊢
  intro v hv hw
  simp only [supp,Finset.mem_union,Finset.mem_image] at hv hw
  rcases hv with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · rcases hw with ⟨j,hj,he⟩ | ⟨j,hj,he⟩
    · exact hd hi ((a10 he) ▸ hj)
    · exact a57 j i he
  · rcases hw with ⟨j,hj,he⟩ | ⟨j,hj,he⟩
    · exact a33 j i he
    · exact hd hi ((a14 he) ▸ hj)
theorem a73 (p:Equiv.Perm (Fin k)) (S T:Finset (Fin k)) :
    evalOn p (S ∪ T)=fun x=>evalOn p S x || evalOn p T x:=by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [evalOn,decide_eq_true_eq,Bool.or_eq_true,Finset.mem_union]
  aesop
theorem a85 (p:Equiv.Perm (Fin k)) (i:Fin k) (hi:p i=i) :
    RO (supp {i}) (evalOn p {i}):=by
  have hr:=ro_and (by simpa using a33 i i) (a34 (row i)) (a34 (col i))
  convert hr using 1
  · simp [supp]
  · funext x
    simp [evalOn,clause,hi]
theorem a90 (p:Equiv.Perm (Fin k)) (hp:Function.Involutive p)
    (i j:Fin k) (hij:i≠j) (hpij:p i=j) :
    RO (supp {i,j}) (evalOn p {i,j}):=by
  have hpji:p j=i:=by rw [← hpij,hp i]
  have hA:=ro_or (by simpa using a33 i j) (a34 (row i)) (a34 (col j))
  have hB:=ro_or (by simpa using a57 i j) (a34 (col i)) (a34 (row j))
  have hd:Disjoint (({row i} ∪ {col j}):Finset (Fin (k+k))) ({col i} ∪ {row j}):=by
    rw [Finset.disjoint_left]
    intro v hv hw
    simp only [Finset.mem_union,Finset.mem_singleton] at hv hw
    rcases hv with rfl | rfl
    · rcases hw with he | he
      · exact a33 i i he
      · exact hij (a10 he)
    · rcases hw with he | he
      · exact hij.symm (a14 he)
      · exact a57 j j he
  have hr:=ro_and hd hA hB
  convert hr using 1
  · ext v
    simp only [supp,Finset.image_insert,Finset.image_singleton,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton]
    tauto
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp only [evalOn,decide_eq_true_eq,Finset.mem_insert,Finset.mem_singleton,
      exists_eq_or_imp,exists_eq_left,clause,hpij,hpji,Bool.and_eq_true,Bool.or_eq_true]
    tauto
theorem a79 (p:Equiv.Perm (Fin k)) (S T:Finset (Fin k))
    (hd:Disjoint S T) (hS:RO (supp S) (evalOn p S)) (hT:RO (supp T) (evalOn p T)) :
    RO (supp (S ∪ T)) (evalOn p (S ∪ T)):=by
  rw [a81,a73]
  exact ro_or (a68 hd) hS hT
theorem a72 (p:Equiv.Perm (Fin k)) (hp:Function.Involutive p)
    (S:Finset (Fin k)) (hS:∀ i ∈ S,p i ∈ S) (hne:S.Nonempty) :
    RO (supp S) (evalOn p S):=by
  classical
  revert hS hne
  refine Finset.strongInductionOn S ?_
  intro S ih hS hne
  obtain ⟨i,hi⟩:=hne
  by_cases hfix:p i=i
  · let T:=S.erase i
    have ht:T ⊂ S:=Finset.erase_ssubset hi
    have hclose:∀ j ∈ T,p j ∈ T:=by
      intro j hj
      have hjs:=Finset.mem_erase.mp hj
      apply Finset.mem_erase.mpr
      constructor
      · intro he
        apply hjs.1
        exact p.injective (he.trans hfix.symm)
      · exact hS j hjs.2
    have heq:S={i} ∪ T:=by simp [T,hi]
    by_cases hempty:T = ∅
    · rw [heq,hempty,Finset.union_empty]
      exact a85 p i hfix
    · rw [heq]
      apply a79 p {i} T
      · simp [T]
      · exact a85 p i hfix
      · exact ih T ht hclose (Finset.nonempty_iff_ne_empty.mpr hempty)
  · let j:=p i
    have hij:i≠j:=Ne.symm hfix
    have hj:j ∈ S:=hS i hi
    have hpji:p j=i:=hp i
    let T:=(S.erase i).erase j
    have ht:T ⊂ S :=
      lt_of_le_of_lt (Finset.erase_subset j (S.erase i)) (Finset.erase_ssubset hi)
    have hclose:∀ a ∈ T,p a ∈ T:=by
      intro a ha
      have h:=Finset.mem_erase.mp ha
      have h':=Finset.mem_erase.mp h.2
      apply Finset.mem_erase.mpr
      constructor
      · intro he
        exact h'.1 (p.injective he)
      · apply Finset.mem_erase.mpr
        constructor
        · intro he
          exact h.1 (p.injective (he.trans hpji.symm))
        · exact hS a h'.2
    have heq:S={i,j} ∪ T:=by
      ext a
      simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        Finset.mem_erase]
      constructor
      · intro ha
        by_cases hai:a=i
        · exact Or.inl (Or.inl hai)
        · by_cases haj:a=j
          · exact Or.inl (Or.inr haj)
          · exact Or.inr ⟨haj,hai,ha⟩
      · rintro ((rfl | rfl) | ⟨-,-,ha⟩)
        · exact hi
        · exact hj
        · exact ha
    by_cases hempty:T = ∅
    · rw [heq,hempty,Finset.union_empty]
      exact a90 p hp i j hij rfl
    · rw [heq]
      apply a79 p {i,j} T
      · simp [T,Finset.disjoint_left]
      · exact a90 p hp i j hij rfl
      · exact ih T ht hclose (Finset.nonempty_iff_ne_empty.mpr hempty)
theorem involution_ro (hk:0 < k) (p:Equiv.Perm (Fin k)) (hp:Function.Involutive p) :
    RO Finset.univ (fun x:Fin (k+k) → Bool=>a5 p (fun i=>x (row i))
      (fun i=>x (col i))):=by
  have h:=a72 p hp Finset.univ (by simp) ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  have hs:supp (Finset.univ:Finset (Fin k))=Finset.univ:=by
    ext v
    simp only [Finset.mem_univ,iff_true]
    induction v using Fin.addCases with
    | left i=>exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    | right i=>exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  rw [hs] at h
  have he:evalOn p Finset.univ=(fun x:Fin (k+k) → Bool=>a5 p (fun i=>x (row i)) (fun i=>x (col i))):=by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [evalOn,clause,a5]
  rw [he] at h
  exact h
end L8.R019.InvolutionRO
namespace L8.R019.InverseBridge
open L8.R017.RowColumn L8.R012.TightReadOnce L8.R012.ReadOncePath
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
theorem a46 {k:ℕ} (p:Equiv.Perm (Fin k)) (i j:Fin k) :
    a5 p (single i) (single j)=decide (i=j):=by
  apply Bool.eq_iff_iff.mpr
  simp only [a5,single,decide_eq_true_eq]
  constructor
  · rintro ⟨a,⟨hai,haj⟩ | ⟨hne,h | h⟩⟩
    · exact hai.symm.trans haj
    · exact False.elim (hne (h.2.trans h.1.symm))
    · exact False.elim (hne (h.2.trans h.1.symm))
  · intro hij
    exact ⟨i,Or.inl ⟨rfl,hij⟩⟩
theorem involution_circuit_of_compiler
    (compileRO:∀ {n:ℕ} {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool},
      RO S f → ∃ C:Circuit,Monotone2 C∧C.size+1=S.card ∧
        ∀ x,C.eval (List.ofFn x)=f x)
    {k:ℕ} (hk:0 < k) (p:Equiv.Perm (Fin k)) (hp:Function.Involutive p) :
    ∃ C:Circuit,Monotone2 C∧C.size+1 ≤ 2*k ∧
      Represents (fun i j:Fin k=>decide (i=j)) C ∧
      ∀ x y,C.eval (List.ofFn x++List.ofFn y)=a5 p x y:=by
  obtain ⟨C,hm,hs,he⟩:=compileRO (InvolutionRO.involution_ro hk p hp)
  have hfull:∀ x y,C.eval (List.ofFn x++List.ofFn y)=a5 p x y:=by
    intro x y
    simpa only [List.ofFn_fin_append,Fin.append_left,Fin.append_right]
      using he (Fin.append x y)
  refine ⟨C,hm,?_,?_,hfull⟩
  · simp only [Finset.card_univ,Fintype.card_fin] at hs
    omega
  · intro i j
    change C.eval (List.ofFn (single i)++List.ofFn (single j))=decide (i=j)
    rw [hfull,a46]
end L8.R019.InverseBridge
namespace L8.R019
theorem official_full:∀ (k:Nat),2 ≤ k → ∀ f:(Fin k → Bool) → (Fin k → Bool) → Bool,
  (∃ C:PEqualNP.CircuitLowerBounds.Circuit,PEqualNP.MetaComplexity.Monotone2 C∧C.size+1 ≤ 2*k ∧
    PEqualNP.Represents.Represents (fun i j:Fin k=>decide (i=j)) C ∧
    ∀ x y,f x y=C.eval (List.ofFn x++List.ofFn y)) ↔
  ∃! p:Equiv.Perm (Fin k),Function.Involutive p ∧
    ∀ x y,f x y=decide (∃ i:Fin k,
        (x i=true∧y i=true) ∨
        (p i≠i∧((x i=true∧x (p i)=true) ∨
          (y i=true∧y (p i)=true)))):=by
  intro k hk f
  constructor
  · exact L8.R017.official_forward k hk f
  · rintro ⟨p,⟨hp,hf⟩,hu⟩
    obtain ⟨C,hm,hs,hr,he⟩:=InverseBridge.involution_circuit_of_compiler
      (fun h=>L8.R020.ROCompiler.ro_circuit_exists h) (by omega:0 < k) p hp
    refine ⟨C,hm,hs,hr,?_⟩
    intro x y
    exact (hf x y).trans (he x y).symm
end L8.R019
theorem L8_thm :
∀ (k:Nat),2 ≤ k → ∀ f:(Fin k → Bool) → (Fin k → Bool) → Bool,
  (∃ C:PEqualNP.CircuitLowerBounds.Circuit,PEqualNP.MetaComplexity.Monotone2 C∧C.size+1 ≤ 2*k ∧
    PEqualNP.Represents.Represents (fun i j:Fin k=>decide (i=j)) C ∧
    ∀ x y,f x y=C.eval (List.ofFn x++List.ofFn y)) ↔
  ∃! p:Equiv.Perm (Fin k),Function.Involutive p ∧
    ∀ x y,f x y=decide (∃ i:Fin k,
        (x i=true∧y i=true) ∨
        (p i≠i∧((x i=true∧x (p i)=true) ∨
          (y i=true∧y (p i)=true)))):=L8.R019.official_full
end
end PEqualNP.Outside.L_meta_33605_aux.Circuits

namespace PEqualNP.Outside.L_meta_33605_aux.Core

private def pairEnds {n : ℕ} (e : Fin n × Fin n) : Finset (Fin n) := {e.1,e.2}

private def edgesOf {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ p e.1 = e.2)

private def binaryEval {n : ℕ} (p : Equiv.Perm (Fin n))
    (x y : Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, (x i = true ∧ y i = true) ∨
    (p i ≠ i ∧ ((x i = true ∧ x (p i) = true) ∨ (y i = true ∧ y (p i) = true))))

private theorem edge_in_row {n : ℕ} (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p)
    (R : Finset (Fin n)) :
    (∃ i, p i ≠ i ∧ i ∈ R ∧ p i ∈ R) ↔ ∃ e ∈ edgesOf p, pairEnds e ⊆ R := by
  constructor
  · rintro ⟨i, hn, hi, hj⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨(p i,i), by simp [edgesOf, h, hp i],
        by simpa only [pairEnds, Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hj hi⟩
    · exact ⟨(i,p i), by simp [edgesOf, h],
        by simpa only [pairEnds, Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi hj⟩
  · rintro ⟨⟨i,j⟩, he, inside⟩
    simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [pairEnds, Finset.insert_subset_iff, Finset.singleton_subset_iff] at inside
    exact ⟨i, he.2 ▸ he.1.ne.symm, inside.1, he.2 ▸ inside.2⟩

private theorem eval_rows {n : ℕ} (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p)
    (R S : Finset (Fin n)) :
    binaryEval p (fun i => decide (i ∈ R)) (fun i => decide (i ∈ S)) = true ↔
      ¬Disjoint R S ∨ (∃ e ∈ edgesOf p, pairEnds e ⊆ R) ∨
        ∃ e ∈ edgesOf p, pairEnds e ⊆ S := by
  simp only [binaryEval, decide_eq_true_eq, Finset.not_disjoint_iff,
    ← edge_in_row _ hp, and_or_left, ← or_assoc, exists_or]

private theorem pair_probe {n : ℕ} (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p)
    (e : Fin n × Fin n) (lt : e.1 < e.2) :
    binaryEval p (fun i => decide (i ∈ pairEnds e)) (fun _ => false) = true ↔
      e ∈ edgesOf p := by
  rw [show (fun _ : Fin n => false) = (fun i => decide (i ∈ (∅ : Finset (Fin n)))) by simp,
    eval_rows p hp]
  simp only [Finset.disjoint_empty_right, not_true_eq_false, false_or]
  constructor
  · rintro (⟨⟨i,j⟩, h, sub⟩ | ⟨⟨i,j⟩, _, sub⟩)
    · simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at h
      have hi := sub (show i ∈ pairEnds (i,j) by simp [pairEnds])
      have hj := sub (show j ∈ pairEnds (i,j) by simp [pairEnds])
      simp only [pairEnds, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases e with ⟨a,b⟩
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (lt_irrefl _ h.1).elim
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      · exact (not_lt_of_ge lt.le h.1).elim
      · exact (lt_irrefl _ h.1).elim
    · exact (Finset.notMem_empty i (sub (by simp [pairEnds]))).elim
  · exact fun h => Or.inl ⟨e,h,Finset.Subset.refl _⟩

private theorem edgesOf_injective {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (hp : Function.Involutive p) (hq : Function.Involutive q)
    (eq : edgesOf p = edgesOf q) : p = q := by
  have moves {a b : Equiv.Perm (Fin n)}
      (ha : Function.Involutive a) (hb : Function.Involutive b)
      (eq : edgesOf a = edgesOf b) (i : Fin n) (hn : a i ≠ i) : a i = b i := by
    rcases lt_or_gt_of_ne hn with h | h
    · have mem : (a i,i) ∈ edgesOf a := by simp [edgesOf, h, ha i]
      rw [eq] at mem
      have app : b (a i) = i := (Finset.mem_filter.mp mem).2.2
      exact (hb (a i)).symm.trans (congrArg b app)
    · have mem : (i,a i) ∈ edgesOf a := by simp [edgesOf, h]
      rw [eq] at mem
      exact ((Finset.mem_filter.mp mem).2.2).symm
  apply Equiv.ext
  intro i
  by_cases h : p i = i
  · by_cases h' : q i = i
    · exact h.trans h'.symm
    · exact (moves hq hp eq.symm i h').symm
  · exact moves hp hq eq i h

private theorem binaryEval_injective {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (hp : Function.Involutive p) (hq : Function.Involutive q)
    (eq : binaryEval p = binaryEval q) : p = q := by
  apply edgesOf_injective hp hq
  ext e
  by_cases lt : e.1 < e.2
  · rw [← pair_probe p hp e lt, ← pair_probe q hq e lt, eq]
  · simp [edgesOf, lt]

private theorem negative_rows {n : ℕ} (p : Equiv.Perm (Fin n))
    (hp : Function.Involutive p) (neg : List (Finset (Fin n) × Finset (Fin n))) :
    (∀ z ∈ neg, binaryEval p (fun i => decide (i ∈ z.1)) (fun i => decide (i ∈ z.2)) = false) ↔
      (∀ z ∈ neg, Disjoint z.1 z.2) ∧
      edgesOf p ⊆ Finset.univ.filter (fun e => e.1 < e.2 ∧
        ∀ z ∈ neg, ¬pairEnds e ⊆ z.1 ∧ ¬pairEnds e ⊆ z.2) := by
  classical
  have rule (z : Finset (Fin n) × Finset (Fin n)) :
      binaryEval p (fun i => decide (i ∈ z.1)) (fun i => decide (i ∈ z.2)) = false ↔
      Disjoint z.1 z.2 ∧ ∀ e ∈ edgesOf p, ¬pairEnds e ⊆ z.1 ∧ ¬pairEnds e ⊆ z.2 := by
    rw [← Bool.not_eq_true, eval_rows p hp]
    push Not
    constructor
    · rintro ⟨d,left,right⟩
      exact ⟨d, fun e he => ⟨left e he, right e he⟩⟩
    · rintro ⟨d,h⟩
      exact ⟨d, fun e he => (h e he).1, fun e he => (h e he).2⟩
  constructor
  · intro h
    refine ⟨fun z hz => ((rule z).mp (h z hz)).1, fun e he => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1,
      fun z hz => ((rule z).mp (h z hz)).2 e he⟩
  · rintro ⟨h,sub⟩ z hz
    exact (rule z).mpr ⟨h z hz, fun e he => (Finset.mem_filter.mp (sub he)).2.2 z hz⟩

private theorem histogram_involutions (n : ℕ) (hn : 2 ≤ n)
    (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n))) (s : ℕ) :
    let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧
      ∀ z ∈ neg, ¬pairEnds e ⊆ z.1 ∧ ¬pairEnds e ⊆ z.2)
    let obs := fun (f : (Fin n → Bool) → (Fin n → Bool) → Bool) (R S : Finset (Fin n)) =>
      f (fun i => decide (i ∈ R)) (fun j => decide (j ∈ S))
    Nat.card {f : (Fin n → Bool) → (Fin n → Bool) → Bool //
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*n ∧
        PEqualNP.Represents.Represents (fun i j : Fin n => decide (i=j)) C ∧
        ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
      (∀ R ∈ pos, obs f R ∅ = true) ∧ (∀ z ∈ neg, obs f z.1 z.2 = false) ∧
      (Finset.univ.filter (fun z : Fin n × Fin n =>
        z.1 < z.2 ∧ obs f (pairEnds z) ∅ = true)).card = s} =
    Nat.card {p : Equiv.Perm (Fin n) // Function.Involutive p ∧
      (∀ R ∈ pos, ∃ e ∈ edgesOf p, pairEnds e ⊆ R) ∧
      ((∀ z ∈ neg, Disjoint z.1 z.2) ∧ edgesOf p ⊆ E) ∧ (edgesOf p).card = s} := by
  classical
  dsimp only
  have law (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p) :
      (∀ R ∈ pos, binaryEval p (fun i => decide (i ∈ R)) (fun i => decide (i ∈ (∅ : Finset (Fin n)))) = true) ↔
      ∀ R ∈ pos, ∃ e ∈ edgesOf p, pairEnds e ⊆ R := by
    simp only [eval_rows p hp, Finset.disjoint_empty_right, not_true_eq_false, false_or]
    have none : ¬ ∃ e ∈ edgesOf p, pairEnds e ⊆ ∅ := by
      rintro ⟨e, _, h⟩
      exact Finset.notMem_empty e.1 (h (by simp [pairEnds]))
    simp only [none, or_false]
  have size (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p) :
      (Finset.univ.filter (fun z : Fin n × Fin n => z.1 < z.2 ∧
        binaryEval p (fun i => decide (i ∈ pairEnds z)) (fun i => decide (i ∈ (∅ : Finset (Fin n)))) = true)) =
      edgesOf p := by
    ext e
    by_cases lt : e.1 < e.2
    · simp [lt, pair_probe p hp e lt]
    · simp [lt, edgesOf]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun ⟨p,hp,hpos,hneg,hs⟩ => ⟨binaryEval p, ?_, ?_, ?_, ?_⟩) ⟨?_,?_⟩
  · exact (PEqualNP.Outside.L_meta_33605_aux.Circuits.L8_thm n hn _).mpr
      ⟨p, ⟨hp,fun _ _ => rfl⟩, fun q hq =>
        binaryEval_injective hq.1 hp (funext fun x => funext fun y => (hq.2 x y).symm)⟩
  · exact (law p hp).mpr hpos
  · exact (negative_rows p hp neg).mpr hneg
  · rwa [size p hp]
  · intro p q eq
    exact Subtype.ext (binaryEval_injective p.2.1 q.2.1 (congrArg Subtype.val eq))
  · rintro ⟨f,hC,hpos,hneg,hs⟩
    obtain ⟨p,⟨hp,hf⟩,_⟩ := (PEqualNP.Outside.L_meta_33605_aux.Circuits.L8_thm n hn f).mp hC
    have ef : f = binaryEval p := funext fun x => funext fun y => hf x y
    subst f
    exact ⟨⟨p,hp,(law p hp).mp hpos,(negative_rows p hp neg).mp hneg,
      by simpa only [size p hp] using hs⟩,rfl⟩

end PEqualNP.Outside.L_meta_33605_aux.Core

namespace PEqualNP.Outside.L_meta_33605.Reverse
def physical {k : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (V k) :=
  (Equiv.equivCongr finSumFinEquiv finSumFinEquiv) (doubled p)
@[simp] theorem physical_L {k} (p : Equiv.Perm (Fin k)) (j : Fin k) : physical p (L j) = R (p j) := by
  change finSumFinEquiv ((doubled p) (finSumFinEquiv.symm (finSumFinEquiv _)))=_
  rw [Equiv.symm_apply_apply]
  rfl
@[simp] theorem physical_R {k} (p : Equiv.Perm (Fin k)) (i : Fin k) : physical p (R i) = L (p.symm i) := by
  change finSumFinEquiv ((doubled p) (finSumFinEquiv.symm (finSumFinEquiv _)))=_
  rw [Equiv.symm_apply_apply]
  rfl
theorem physical_inv {k} (p : Equiv.Perm (Fin k)) : Function.Involutive (physical p) := by
  intro u
  rcases vertex u with ⟨j,rfl⟩ | ⟨i,rfl⟩ <;> simp
theorem physical_inj {k} : Function.Injective (@physical k) := by
  intro p q eq
  apply Equiv.ext
  intro j
  have h:=congrArg (fun z : Equiv.Perm (V k)=>z (L j)) eq
  simpa using h
def arcs {k} (A : Matrix (Fin k) (Fin k) Bool) : Finset (V k × V k) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ ∀ z ∈ negatives A,
    ¬({e.1,e.2} : Finset (V k)) ⊆ z.1 ∧ ¬({e.1,e.2} : Finset (V k)) ⊆ z.2)
end PEqualNP.Outside.L_meta_33605.Reverse

namespace PEqualNP.Outside.L_meta_33605_aux.Core
open PEqualNP.Outside.L_meta_33605.Reverse
open scoped Classical
private def covers {k} (p : Equiv.Perm (V k)) :=
    ∀ Q∈positives k, ∃ e∈edgesOf p, pairEnds e ⊆ Q
private theorem onto_left {k} (A : Matrix (Fin k) (Fin k) Bool) (p : Equiv.Perm (V k))
    (cover : covers p) (inside : edgesOf p ⊆ arcs A) :
    ∀ j, ∃ i, p (L j)=R i ∧ A i j=true := by
  intro j
  have has : window j ∈ positives k := List.mem_map.mpr ⟨j,by simp,rfl⟩
  obtain ⟨e,mem,sub⟩:=cover _ has
  obtain ⟨j',i,hj,hi,yes⟩:=(admitted_iff A e.1 e.2).mp ((Finset.mem_filter.mp (inside mem)).2)
  have he := sub (show e.1∈pairEnds e by simp [pairEnds,pair_subset])
  rw [hj] at he
  have ej := (mem_Lwin j j').mp he
  subst j'
  have move := (Finset.mem_filter.mp mem).2.2
  rw [hj,hi] at move
  exact ⟨i,move,yes⟩

private theorem hit_edges {k} (p : Equiv.Perm (Fin k)) :
    edgesOf (physical p) = Finset.univ.image (fun j=>(L j,R (p j))) := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨lt,move⟩:=(Finset.mem_filter.mp h).2
    rcases vertex e.1 with ⟨j,hj⟩ | ⟨i,hi⟩
    · rw [hj,physical_L] at move
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,Prod.ext hj.symm move⟩
    · rw [hi,physical_R] at move
      rw [hi,←move] at lt
      exact False.elim ((left_right (p.symm i) i).asymm lt)
  · intro h
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,left_right _ _,physical_L _ _⟩
private theorem hit_size {k} (p : Equiv.Perm (Fin k)) : (edgesOf (physical p)).card=k := by
  rw [hit_edges,Finset.card_image_of_injective]
  · simp
  · intro a b eq
    exact (left_eq a b).mp (congrArg Prod.fst eq)
private theorem hit_covers {k} (p : Equiv.Perm (Fin k)) : covers (physical p) := by
  intro Q hQ
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hQ
  refine ⟨(L j,R (p j)),?_,?_⟩
  · rw [hit_edges]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · simp [pairEnds,pair_subset]
private theorem hit_admitted {k} (A : Matrix (Fin k) (Fin k) Bool) (p : Equiv.Perm (Fin k)) (hp : Valid A p) :
    edgesOf (physical p) ⊆ arcs A := by
  rw [hit_edges]
  intro e he
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(admitted_iff A _ _).mpr ⟨j,p j,rfl,rfl,hp j⟩⟩
private theorem recover {k} (A : Matrix (Fin k) (Fin k) Bool) (g : Equiv.Perm (V k))
    (inv : Function.Involutive g) (cover : covers g) (inside : edgesOf g⊆arcs A) :
    ∃ p : Equiv.Perm (Fin k), Valid A p ∧ physical p=g := by
  classical
  choose img hm good using onto_left A g cover inside
  have inj : Function.Injective img := by
    intro i j eq
    apply (left_eq i j).mp
    apply g.injective
    rw [hm,hm,eq]
  let p : Equiv.Perm (Fin k) := Equiv.ofBijective img ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨p,good,?_⟩
  apply Equiv.ext
  intro v
  rcases vertex v with ⟨j,rfl⟩ | ⟨i,rfl⟩
  · exact (physical_L p j).trans (hm j).symm
  · have eq : g (L (p.symm i))=R i :=
      (hm _).trans (congrArg R (p.apply_symm_apply i))
    exact (physical_R p i).trans ((inv (L (p.symm i))).symm.trans (congrArg g eq))

private theorem empty_banks {k} (A : Matrix (Fin k) (Fin k) Bool) : ∀ z∈negatives A, Disjoint z.1 z.2 := by
  intro z hz
  simp only [negatives,List.mem_cons,List.mem_map] at hz
  rcases hz with rfl | rfl | ⟨j,_,rfl⟩ <;> simp
private def FitPerm {k} (A : Matrix (Fin k) (Fin k) Bool) (s : ℕ) (g : Equiv.Perm (V k)) :=
  Function.Involutive g ∧ covers g ∧ ((∀ z∈negatives A,Disjoint z.1 z.2) ∧ edgesOf g⊆arcs A) ∧ (edgesOf g).card=s
theorem matching_to_permanent {k} (A : Matrix (Fin k) (Fin k) Bool) (s : ℕ) :
    Nat.card (Subtype (FitPerm A s))=if s=k then (indicator A).permanent else 0 := by
  classical
  split
  next eq =>
    subst s
    rw [←count_valid A]
    symm
    apply Nat.card_congr
    apply Equiv.ofBijective (fun p=>⟨physical p.1,physical_inv p.1,hit_covers p.1,
      ⟨empty_banks A,hit_admitted A p.1 p.2⟩,hit_size p.1⟩)
    constructor
    · intro p q eq
      exact Subtype.ext (physical_inj (congrArg Subtype.val eq))
    · rintro ⟨g,inv,cover,⟨_,inside⟩,_⟩
      obtain ⟨p,ok,eq⟩:=recover A g inv cover inside
      exact ⟨⟨p,ok⟩,Subtype.ext eq⟩
  next ne =>
    haveI : IsEmpty (Subtype (FitPerm A s)) := by
      constructor
      rintro ⟨g,inv,cover,⟨_,inside⟩,card⟩
      obtain ⟨p,_,rfl⟩:=recover A g inv cover inside
      exact ne (card.symm.trans (hit_size p))
    simp
end PEqualNP.Outside.L_meta_33605_aux.Core

namespace PEqualNP.Outside.L_meta_33605.Reverse
abbrev FunctionOn (n : ℕ) := (Fin n → Bool) → (Fin n → Bool) → Bool
def observe {n} (f : FunctionOn n) (U V : Finset (Fin n)) :=
  f (fun i=> decide (i∈U)) (fun j=>decide (j∈V))
def fitsBoard {k} (A : Matrix (Fin k) (Fin k) Bool) (f : FunctionOn (k+k)) : Prop :=
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1≤2*(k+k) ∧
    PEqualNP.Represents.Represents (fun i j : V k=>decide (i=j)) C ∧
    ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
  (∀ U∈positives k,observe f U ∅=true) ∧ (∀ z∈negatives A,observe f z.1 z.2=false)
def valueSize {k} (f : FunctionOn (k+k)) : Nat := (Finset.univ.filter (fun z : V k×V k =>
  z.1<z.2 ∧ observe f {z.1,z.2} ∅=true)).card
noncomputable def hist {k} (A : Matrix (Fin k) (Fin k) Bool) (s : ℕ) :=
  Nat.card {f : FunctionOn (k+k) // fitsBoard A f ∧ valueSize f=s}
def hword (n : ℕ) := List.replicate n true ++ [false]
def bankword {k} (S : Finset (V k)) := (List.finRange (k+k)).map (fun i=>decide (i∈S))
def inputWord {k} (A : Matrix (Fin k) (Fin k) Bool) :=
  hword (k+k) ++ hword (positives k).length ++ (positives k).flatMap bankword ++
  hword (negatives A).length ++ (negatives A).flatMap (fun z=>bankword z.1++bankword z.2)
theorem length_flat {α β} (l : List α) (f : α→List β) (w : ℕ) (h : ∀ i,(f i).length=w) :
    (l.flatMap f).length = l.length*w := by
  induction l with
  | nil=>simp
  | cons i l ih => simp [h,ih,Nat.succ_mul,Nat.add_comm]
theorem inputWord_length {k} (A : Matrix (Fin k) (Fin k) Bool) :
    (inputWord A).length = 6*k^2 + 12*k+5 := by
  have B (s : Finset (V k)) : (bankword s).length=k+k := by simp [bankword]
  have C (z : Finset (V k) × Finset (V k)) : (bankword z.1++bankword z.2).length=(k+k)+(k+k) := by simp [B]
  rw [inputWord]
  simp only [List.length_append,length_flat _ _ _ B,length_flat _ _ _ C,(number_banks A).1,
    (number_banks A).2,hword,List.length_replicate,List.length_cons,List.length_nil]
  ring
end PEqualNP.Outside.L_meta_33605.Reverse
namespace PEqualNP.Outside.L_meta_33605_aux.Core
open PEqualNP.Outside.L_meta_33605.Reverse
theorem physical_permanent_bins {k} (hk : 0<k) (A : Matrix (Fin k) (Fin k) Bool) (s : ℕ) :
    hist A s = if s=k then (indicator A).permanent else 0 := by
  classical
  have base:=histogram_involutions (k+k) (by omega) (positives k) (negatives A) s
  have eq : hist A s = Nat.card (Subtype (FitPerm A s)) := by
    change hist A s = Nat.card {p : Equiv.Perm (V k) // FitPerm A s p}
    simp only [hist,fitsBoard,valueSize,observe,pairEnds,covers,FitPerm,arcs,admitted,and_assoc] at base ⊢
    first | exact base | convert base using 1 <;> congr! 25 <;> first | apply Subsingleton.elim | rfl
  rw [eq,matching_to_permanent]
end PEqualNP.Outside.L_meta_33605_aux.Core
namespace PEqualNP.Outside.L_meta_33605.Reverse
def frameWord (v : ℕ) := v.bits.flatMap (fun b=>[true,b])++[false]
theorem frameZero : frameWord 0=[false] := by decide
theorem singleton_frames {α : Type*} (l : List α) :
    (l.flatMap (fun _=>[false]))=List.replicate l.length false := by
  induction l with
  | nil=>rfl
  | cons a t ih=>simp [ih,List.replicate_succ]

theorem keep_last {ℓ k : Nat} (time : ℓ=k+1) (z : Fin ℓ→Nat)
    (low : ∀ i : Fin ℓ,i.val<k → z i=0) :
    (List.finRange ℓ).flatMap (fun i=>frameWord (z i)) =
      List.replicate k false ++ frameWord (z ⟨k,by omega⟩) := by
  let top : Fin ℓ := ⟨k,by omega⟩
  let f (i : Nat) := if i=k then frameWord (z top) else [false]
  have rewriteEntry (v : Fin ℓ) : frameWord (z v)=f v.val := by
    by_cases h : v.val=k
    · have eq : v=top := Fin.ext h
      simp [f,h,eq,top]
    · have lt := v.isLt
      rw [low v (by omega),frameZero]
      simp [f,h]
  have numbers : (List.finRange ℓ).map Fin.val = List.range ℓ := by
    apply List.ext_getElem <;> simp
  have early : (List.range k).flatMap f=List.replicate k false := by
    have e : (List.range k).flatMap f=(List.range k).flatMap (fun _=>[false]) := by
      apply List.flatMap_congr
      intro i hi
      have h := List.mem_range.mp hi
      simp [f,Nat.ne_of_lt h]
    rw [e,singleton_frames,List.length_range]
  calc
    _ = ((List.finRange ℓ).map Fin.val).flatMap f := by
      rw [List.flatMap_map]
      apply List.flatMap_congr
      exact fun i _=>rewriteEntry i
    _ = _ := by
      have rangeEq : List.range ℓ = List.range k ++ [k] := by rw [time,List.range_succ]
      rw [numbers,rangeEq,List.flatMap_append,early]
      simp [f,top]

theorem drop_prefix (u v w tail : List Bool) :
    (u++v++(w++tail)).drop (u.length+v.length+w.length)=tail := by
  have eq : u++v++(w++tail)=(u++v++w)++tail := by simp [List.append_assoc]
  rw [eq,←List.length_append,←List.length_append]
  simp
end PEqualNP.Outside.L_meta_33605.Reverse

namespace PEqualNP.Outside.L_meta_33605.Reverse
def Original : Prop :=
let header := fun j : Nat => List.replicate j true ++ [false]
let fast := fun f : List Bool → List Bool =>
  ∃ M : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f,
    ∀ i, Finite (M.tm.Γ i)

let frame := fun j : Nat => j.bits.flatMap (fun b => [true,b]) ++ [false]
∃ (count : List Bool → List Bool) (d : Nat), fast count ∧
∀ (n : Nat), 2 ≤ n →
  ∀ (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n))),
  let ends := fun e : Fin n × Fin n => ({e.1,e.2} : Finset (Fin n))
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧
    ∀ z ∈ neg, ¬(ends e ⊆ z.1) ∧ ¬(ends e ⊆ z.2))
  let proper := fun (X : Finset (Fin n)) (side : Fin n → Bool) =>
    ∀ e ∈ E, e.1 ∉ X → e.2 ∉ X → side e.1 ≠ side e.2
  (∀ R ∈ pos, ∀ e ∈ E, ends e ⊆ R → ∀ f ∈ E, ends f ⊆ R →
    ¬Disjoint (ends e) (ends f)) →
  let Fn := (Fin n → Bool) → (Fin n → Bool) → Bool
  let obs := fun (f : Fn) (R S : Finset (Fin n)) =>
    f (fun i => decide (i ∈ R)) (fun j => decide (j ∈ S))
  let fits := fun f : Fn => (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*n ∧
    PEqualNP.Represents.Represents (fun i j : Fin n => decide (i=j)) C ∧
    ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
    (∀ R ∈ pos, obs f R ∅ = true) ∧ (∀ z ∈ neg, obs f z.1 z.2 = false)

  let size := fun f : Fn => (Finset.univ.filter (fun z : Fin n × Fin n =>
    z.1 < z.2 ∧ obs f {z.1,z.2} ∅ = true)).card
  let hist := fun s : Nat => Nat.card {f : Fn // fits f ∧ size f = s}

  let bank := fun R : Finset (Fin n) => (List.finRange n).map (fun i => decide (i ∈ R))
  let input := header n ++ header pos.length ++ pos.flatMap bank ++
    header neg.length ++ neg.flatMap (fun z => bank z.1 ++ bank z.2)

  ∀ (q b a : Nat), 2 ≤ b → 1 ≤ a →
    let possible := ∃ (X : Finset (Fin n)) (side : Fin n → Bool), X.card ≤ q ∧ proper X side
    let prefixBits := header q ++ header b ++ header a ++ input
    let ell := 2^(d*(q+1)) * (prefixBits.length+2)^d
    let out := fun tape : Fin ell → Bool => count (prefixBits ++ List.ofFn tape)
    (∀ tape, out tape = [] ↔ ¬possible) ∧
    (possible → ∃ (X : Finset (Fin n)) (side : Fin n → Bool),
      X.card ≤ q ∧ proper X side ∧
      ∃ z : (Fin ell → Bool) → Fin (n/2+1) → Nat,
        (∀ tape, out tape = bank X ++ List.ofFn side ++
          (List.finRange (n/2+1)).flatMap (fun s => frame (z tape s))) ∧
        (∀ tape s, z tape s = 0 ↔ hist s.val = 0) ∧
        2^a * Nat.card {tape : Fin ell → Bool // ∀ s : Fin (n/2+1),
          (4*b-4)*hist s.val ≤ z tape s ∧ z tape s ≤ (4*b+4)*hist s.val} ≥ (2^a-1)*2^ell)
end PEqualNP.Outside.L_meta_33605.Reverse
namespace PEqualNP.Outside.L_meta_33605.Reverse
abbrev Bits := List Bool
def fast (f : Bits→Bits) : Prop :=
  ∃ M : Turing.TM2ComputableInPolyTime (fun x : Bits=>x) (fun x : Bits=>x) f,
    ∀ i,Finite (M.tm.Γ i)
def queryPrefix {k} (A : Matrix (Fin k) (Fin k) Bool) (a b : ℕ) :=
  hword 0 ++ hword b ++ hword a ++ inputWord A
theorem prefix_length {k} (A : Matrix (Fin k) (Fin k) Bool) (a b : ℕ) :
    (queryPrefix A a b).length=6*k^2+12*k+a+b+8 := by
  simp only [queryPrefix,List.length_append,inputWord_length,hword,List.length_replicate,List.length_cons,List.length_nil]
  omega
theorem reverse_estimator (posted : Original) : ∃ (count : Bits→Bits) (d : ℕ), fast count ∧
    ∀ {k : ℕ}, 0<k → ∀ (A : Matrix (Fin k) (Fin k) Bool) (a b : ℕ), 2≤b → 1≤a →
    let ℓ := 2^(d*(0+1))*((queryPrefix A a b).length+2)^d
    ∃ z : (Fin ℓ→Bool)→Nat,
      (∀ tape,(count (queryPrefix A a b++List.ofFn tape)).drop (5*k)=frameWord (z tape)) ∧
      (∀ tape,z tape=0 ↔ (indicator A).permanent=0) ∧
      2^a*Nat.card {tape : Fin ℓ→Bool // (4*b-4)*(indicator A).permanent≤z tape ∧
        z tape≤(4*b+4)*(indicator A).permanent} ≥ (2^a-1)*2^ℓ := by
  classical
  obtain ⟨count,d,fc,law⟩:=posted
  refine ⟨count,d,fc,?_⟩
  intro k hk A a b hb ha ℓ
  let h:=law (k+k) (by omega) (positives k) (negatives A)
  have star : ∀ Q∈positives k, ∀ e∈arcs A, ({e.1,e.2}:Finset (V k))⊆Q →
      ∀ f∈arcs A, ({f.1,f.2}:Finset (V k))⊆Q → ¬Disjoint ({e.1,e.2}:Finset (V k)) {f.1,f.2} := by
    intro Q hQ e he sub f hf sub'
    exact same_row A Q hQ _ _ _ _ ((Finset.mem_filter.mp he).2) ((Finset.mem_filter.mp hf).2) sub sub'
  have existsColor : ∃ (X : Finset (V k)) (side : V k→Bool), X.card≤0 ∧
      ∀ e∈arcs A,e.1∉X → e.2∉X → side e.1≠side e.2 := by
    refine ⟨∅,fun i=>decide (i∈cols),by simp,?_⟩
    exact fun e he _ _=>residual_color A _ _ ((Finset.mem_filter.mp he).2)
  have special:=((h star) 0 b a hb ha).2 existsColor
  let num:=(k+k)/2+1
  have num_eq : num=k+1 := by dsimp [num];omega
  let top : Fin num := ⟨k,by omega⟩
  let out (t : Fin ℓ→Bool) := count (queryPrefix A a b ++ List.ofFn t)
  change ∃ (X : Finset (V k)) (side : V k→Bool), X.card≤0 ∧ (∀ e∈arcs A,e.1∉X → e.2∉X → side e.1≠side e.2) ∧ ∃ est : (Fin ℓ→Bool)→Fin num→Nat,
    (∀ t,out t=bankword X++List.ofFn side++(List.finRange num).flatMap (fun i=>frameWord (est t i))) ∧
    (∀ t i,est t i=0 ↔ hist A i.val=0) ∧
    2^a * Nat.card {t : Fin ℓ→Bool // ∀ i : Fin num, (4*b-4)*hist A i.val≤est t i ∧
      est t i≤(4*b+4)*hist A i.val} ≥ (2^a-1)*2^ℓ at special
  obtain ⟨X,side,_,_,est,enc,zero,prob⟩:=special
  have bins:=PEqualNP.Outside.L_meta_33605_aux.Core.physical_permanent_bins hk A
  have other (t : Fin ℓ→Bool) (i : Fin num) (lt : i.val<k) : est t i=0 :=
    (zero t i).mpr (by simp [bins,Nat.ne_of_lt lt])
  refine ⟨fun t=>est t top,?_,?_,?_⟩
  · intro t
    have e:=enc t
    rw [keep_last num_eq (est t) (other t)] at e
    change (out t).drop (5*k)=_
    rw [e]
    have len : (bankword X).length+(List.ofFn side).length+(List.replicate k false).length=5*k := by
      simp [bankword];omega
    rw [←len]
    exact drop_prefix _ _ _ _
  · intro t
    simpa [bins,top] using zero t top
  · have eq (t : Fin ℓ→Bool) :
        (∀ i : Fin num,(4*b-4)*hist A i.val≤est t i ∧ est t i≤(4*b+4)*hist A i.val) ↔
        (4*b-4)*(indicator A).permanent≤est t top ∧ est t top≤(4*b+4)*(indicator A).permanent := by
      constructor
      · intro all
        simpa [bins,top] using all top
      · intro good i
        by_cases hit : i.val=k
        · have e : i=top := Fin.ext hit
          subst i
          simpa [bins,top] using good
        · have bound:=i.isLt
          rw [other t i (by omega),bins,if_neg hit]
          simp
    have same := Nat.card_congr (Equiv.subtypeEquivRight eq)
    simpa only [same] using prob
end PEqualNP.Outside.L_meta_33605.Reverse
