import PEqualNP.Defs

namespace MatrixSignedSupport
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
namespace RepReads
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

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

/-- The wires that decide a set `N` of wires: at most one more per gate. -/
theorem needed (n : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ N : Finset ℕ, ∃ N' : Finset ℕ, N'.card ≤ N.card + gs.length ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        (∀ i ∈ N', x.getD i false = y.getD i false) →
        ∀ i ∈ N, (wiresFrom gs x).getD i false = (wiresFrom gs y).getD i false := by
  induction gs using List.reverseRecOn with
  | nil => intro N; exact ⟨N, by simp, fun x y _ _ h => h⟩
  | append_singleton gs g ih =>
    intro N
    have hgs : ∀ g ∈ gs, g.inputs.length ≤ 2 := fun g' h => hg g' (List.mem_append_left _ h)
    have hg2 : g.inputs.length ≤ 2 := hg g (by simp)
    by_cases hm : n + gs.length ∈ N
    · obtain ⟨N', hc, hN⟩ := ih hgs (N.erase (n + gs.length) ∪ g.inputs.toFinset)
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · have h1 := Finset.card_union_le (N.erase (n + gs.length)) g.inputs.toFinset
        have h2 := Finset.card_erase_of_mem hm
        have h3 := List.toFinset_card_le g.inputs
        have h4 : 0 < N.card := Finset.card_pos.2 ⟨_, hm⟩
        rw [List.length_append, List.length_singleton]
        omega
      · have H := hN x y hx hy h
        rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        split_ifs with hk
        · congr 1
          apply List.map_congr_left
          intro a ha
          exact H a (Finset.mem_union_right _ (List.mem_toFinset.2 ha))
        · exact H i (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hk, hi⟩))
    · obtain ⟨N', hc, hN⟩ := ih hgs N
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · rw [List.length_append, List.length_singleton]; omega
      · rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        have hk : i ≠ n + gs.length := fun h => hm (h ▸ hi)
        rw [if_neg hk, if_neg hk]
        exact hN x y hx hy h i hi

/-- AND and OR gates are monotone. -/
theorem op_mono (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (S T : ℕ → Bool) (h : ∀ i, S i = true → T i = true)
    (he : g.op.eval (g.inputs.map S) = true) : g.op.eval (g.inputs.map T) = true := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop <;> rw [hop] at he ⊢
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at he ⊢
    exact fun i hi => h i (he i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at he ⊢
    obtain ⟨i, hi, hv⟩ := he
    exact ⟨i, hi, h i hv⟩

theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (wiresFrom gs x).getD i false = true → (wiresFrom gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => exact h
  | append_singleton gs g ih =>
    have H := ih fun g' h' => hg g' (List.mem_append_left _ h')
    intro i
    rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom, length_wiresFrom,
      hl]
    split_ifs with hk
    · exact op_mono g (hg g (by simp)) _ _ H
    · exact H i

/-- The input with the vertices of `P` on (wires). -/
def inp (N : ℕ) (P : Finset ℕ) : List Bool := List.ofFn fun i : Fin N => decide ((i : ℕ) ∈ P)

theorem inp_getD (N : ℕ) (P : Finset ℕ) (i : ℕ) :
    (inp N P).getD i false = decide (i < N ∧ i ∈ P) := by
  unfold inp
  by_cases h : i < N <;> simp [List.getD_eq_getElem?_getD, h]

theorem oneEach_eq {n m : ℕ} (u : Fin n) (v : Fin m) :
    oneEach u v = inp (n + m) {(u : ℕ), n + (v : ℕ)} := by
  have hu := u.2
  have hv := v.2
  apply List.ext_getElem
  · simp [oneEach, inp]
  · intro i h1 h2
    simp only [oneEach, inp, List.length_append, List.length_ofFn] at h1 h2 ⊢
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi)]
      simp only [List.getElem_ofFn, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton,
        decide_eq_decide]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff, Finset.mem_insert,
        Finset.mem_singleton, decide_eq_decide]
      omega

/-- The left vertices that must be read. -/
def forcedL {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun u => ∃ v, A u v = true ∧ ∃ u', A u' v = false

/-- The right vertices that must be read. -/
def forcedR {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun v => ∃ u, A u v = true ∧ ∃ w, A u w = false

/-- The vertices that must be read number at most the size plus one. -/
theorem reads_le {n m s : ℕ} (A : Fin n → Fin m → Bool) (h : RepSizeAtMost A s) :
    (forcedL A).card + (forcedR A).card ≤ s + 1 := by
  obtain ⟨C, hC, hs, hR⟩ := h
  obtain ⟨S, hcard, hS⟩ := needed (n + m) C.gates (fun g hg => (hC g hg).2) {C.output}
  have hop : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
    fun g hg => (hC g hg).1
  have hev : ∀ P, C.eval (inp (n + m) P) =
      (wiresFrom C.gates (inp (n + m) P)).getD C.output false := fun P => rfl
  -- turning off an unread wire changes nothing
  have hoff : ∀ P w, w ∉ S → C.eval (inp (n + m) P) = C.eval (inp (n + m) (P.erase w)) := by
    intro P w hw
    rw [hev, hev]
    refine hS _ _ (by simp [inp]) (by simp [inp]) (fun i hi => ?_) _ (Finset.mem_singleton_self _)
    rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
    have : i ≠ w := fun e => hw (e ▸ hi)
    tauto
  have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → C.eval (inp (n + m) P) = true →
      C.eval (inp (n + m) Q) = true := by
    intro P Q hPQ
    rw [hev, hev]
    refine mono C.gates hop _ _ (by simp [inp]) (fun i => ?_) _
    rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
  have hA : ∀ (u : Fin n) (v : Fin m), C.eval (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
    intro u v
    rw [← oneEach_eq]; exact hR u v
  have hL : ∀ u ∈ forcedL A, (u : ℕ) ∈ S := by
    intro u hu
    obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
    rw [hA, h1] at e
    have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hRr : ∀ v ∈ forcedR A, n + (v : ℕ) ∈ S := by
    intro v hv
    obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
    rw [hA, h1] at e
    have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hsub : (forcedL A).image (fun u : Fin n => (u : ℕ)) ∪
      (forcedR A).image (fun v : Fin m => n + (v : ℕ)) ⊆ S := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi; exact hL u hu
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi; exact hRr v hv
  have hdis : Disjoint ((forcedL A).image (fun u : Fin n => (u : ℕ)))
      ((forcedR A).image (fun v : Fin m => n + (v : ℕ))) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
    have := u.2
    omega
  have hcc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
    Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))] at hcc
  rw [Finset.card_singleton] at hcard
  have : C.gates.length ≤ s := hs
  omega

end RepReads
namespace Signed
def pushBool (vs : List Bool) (g : Gate) := vs++[g.op.eval (g.inputs.map fun i => vs.getD i false)]
def cost (g : Gate) : ℕ := match g.op with | .not => 1 | _ => 0
def tally (gs : List Gate) : ℕ := (gs.map cost).sum
theorem tally_eq (D : Circuit) : tally D.gates=PEqualNP.NotBracket.notCount D := by
  unfold tally PEqualNP.NotBracket.notCount
  induction D.gates with
  | nil => rfl
  | cons g gs ih => cases e:g.op <;> simp [cost,ih,e] <;> omega

def argsOf (g : Gate) : List ℕ := match g.op with | .not => g.inputs.take 1 | _ => g.inputs
def fee (g : Gate) : ℕ := match g.op with | .not => 0 | _ => 1
def binaryCount (C : Circuit) : ℕ := (C.gates.map fee).sum

def before (n : ℕ) (g : Gate) (w : Finset ℕ) : Finset ℕ :=
  if n∈w then w.erase n ∪ (argsOf g).toFinset else w
def backwards : ℕ → List Gate → Finset ℕ → Finset ℕ
  | _,[],w => w
  | n,g::gs,w => before n g (backwards (n+1) gs w)
def support (n : ℕ) (C : Circuit) := backwards n C.gates {C.output}

theorem args_count (g : Gate) (h : g.inputs.length≤2) : (argsOf g).length≤fee g+1 := by
  cases op:g.op <;> simp [argsOf,fee,op,h]

theorem before_card (n : ℕ) (g : Gate) (w : Finset ℕ) (h : g.inputs.length≤2) :
    (before n g w).card ≤ w.card+fee g := by
  by_cases hn : n∈w
  · rw [before,ite_eq_left hn]
    have a:=Finset.card_union_le (w.erase n) (argsOf g).toFinset
    rw [Finset.card_erase_of_mem hn] at a
    have b:=(List.toFinset_card_le (argsOf g)).trans (args_count g h)
    have positive:=Finset.card_pos.mpr ⟨n,hn⟩
    omega
  · simp [before,hn]

theorem support_bound (n : ℕ) (C : Circuit) (h : ∀g∈C.gates, g.inputs.length≤2) :
    (support n C).card ≤ binaryCount C+1 := by
  have all (gs : List Gate) (w : Finset ℕ) (k : ℕ) (lg : ∀g∈gs,g.inputs.length≤2) :
      (backwards k gs w).card ≤ w.card+(gs.map fee).sum := by
    induction gs generalizing k with
    | nil => simp [backwards]
    | cons g gs ih =>
      have rem:=ih (k+1) (fun t ht => lg t (by simp [ht]))
      have drop:=before_card k g (backwards (k+1) gs w) (lg g (by simp))
      simp only [backwards,List.map_cons,List.sum_cons]
      omega
  simpa [support,binaryCount,Nat.add_comm] using all C.gates {C.output} n h

theorem fee_tally (C : Circuit) : binaryCount C+PEqualNP.NotBracket.notCount C=C.size := by
  rw [←tally_eq]
  unfold binaryCount tally Circuit.size
  induction C.gates with
  | nil => rfl
  | cons g gs ih => cases hg:g.op <;> simp [fee,cost,hg] <;> omega

theorem snoc_other {α : Type} (l : List α) (x d : α) {j : ℕ} (h : j≠l.length) :
    (l++[x]).getD j d=l.getD j d := by
  by_cases lt : j < l.length
  · exact List.getD_append _ _ _ _ lt
  · rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by omega)]

def Preserves (R : Bool → Bool → Prop) (g : Gate) : Prop :=
  ∀f h : ℕ→Bool, (∀i∈argsOf g,R (f i) (h i)) → R (g.op.eval (g.inputs.map f)) (g.op.eval (g.inputs.map h))

theorem preserves_eq (g : Gate) : Preserves Eq g := by
  intro f h yes
  by_cases hn:g.op=.not
  · cases hi:g.inputs with
    | nil => simp [hi]
    | cons a l =>
      have e:=yes a (by simp [argsOf,hn,hi])
      simp [hn,hi,GateOp.eval,e]
  · have eq : g.inputs.map f=g.inputs.map h := List.map_congr_left (fun i hi => yes i (by
        cases op:g.op <;> simp_all [argsOf]))
    rw [eq]

def rises (x y : Bool) : Prop := x=true → y=true
theorem step_compare (R : Bool→Bool→Prop) (g : Gate) (w : Finset ℕ) (u v : List Bool)
    (same : u.length=v.length) (rule : Preserves R g)
    (rel : ∀i∈before u.length g w,R (u.getD i false) (v.getD i false)) :
    ∀i∈w,R ((pushBool u g).getD i false) ((pushBool v g).getD i false) := by
  intro i hi
  by_cases isNew:i=u.length
  · subst i
    have hv : v.length∈w := same ▸ hi
    have a : (pushBool u g).getD u.length false=g.op.eval (g.inputs.map fun i => u.getD i false) := by simp [pushBool]
    have b : (pushBool v g).getD u.length false=g.op.eval (g.inputs.map fun i => v.getD i false) := by rw [same];simp [pushBool]
    rw [a,b]
    apply rule
    intro j hj
    exact rel j (by simp only [before,ite_eq_left hi];exact Finset.mem_union_right _ (List.mem_toFinset.mpr hj))
  · have ne : i≠v.length := fun e => isNew (e.trans same.symm)
    change R ((_++[_]).getD i false) ((_++[_]).getD i false)
    rw [snoc_other _ _ _ isNew,snoc_other _ _ _ ne]
    apply rel
    by_cases hit:u.length∈w
    · exact (by rw [before,ite_eq_left hit];exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨isNew,hi⟩))
    · simpa [before,hit] using hi

theorem cone_compare (R : Bool→Bool→Prop) (gs : List Gate) (w : Finset ℕ) (u v : List Bool)
    (sz : u.length=v.length) (rules : ∀g∈gs,Preserves R g)
    (rel : ∀i∈backwards u.length gs w,R (u.getD i false) (v.getD i false)) :
    ∀i∈w,R ((gs.foldl pushBool u).getD i false) ((gs.foldl pushBool v).getD i false) := by
  induction gs generalizing u v with
  | nil => exact rel
  | cons g gs ih =>
    have next : (pushBool u g).length=u.length+1 := by simp [pushBool]
    apply ih (pushBool u g) (pushBool v g) (by simp [pushBool,sz]) (fun t ht => rules t (by simp [ht]))
    rw [next]
    exact step_compare R g _ u v sz (rules g (by simp)) rel

theorem eval_compare (R : Bool→Bool→Prop) (C : Circuit) (n : ℕ) (u v : List Bool)
    (hu : u.length=n) (hv : v.length=n) (rules : ∀g∈C.gates,Preserves R g)
    (rel : ∀i∈support n C,R (u.getD i false) (v.getD i false)) : R (C.eval u) (C.eval v) := by
  exact cone_compare R C.gates {C.output} u v (hu.trans hv.symm) rules (hu.symm ▸ rel) _ (by simp)

end Signed
def Agrees {n m : Nat} (A : Fin n → Fin m → Bool) (S : Finset (Fin (n+m))) : Prop :=
  ∀ (i : Fin n) (j : Fin m) (k : Fin n) (l : Fin m),
    (∀ z ∈ S, (oneEach i j).getD z.val false = (oneEach k l).getD z.val false) → A i j = A k l

theorem exists_support {n m : Nat} (A : Fin n → Fin m → Bool) (C : Circuit)
    (fan : FanInTwo C) (rep : Represents A C) (pos : 0 < PEqualNP.NotBracket.notCount C) :
    ∃ S : Finset (Fin (n+m)), S.card ≤ C.size ∧ Agrees A S := by
  classical
  let U := Signed.support (n+m) C
  let S := (Finset.univ : Finset (Fin (n+m))).filter (fun z => z.val ∈ U)
  have inj : Function.Injective (fun z : Fin (n+m) => z.val) := fun _ _ h => Fin.ext h
  have sub : S.image (fun z => z.val) ⊆ U := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hz).2
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective S inj] at card
  have bound : U.card ≤ Signed.binaryCount C + 1 := Signed.support_bound (n+m) C (fun g hg => (fan g hg).2)
  have tally := Signed.fee_tally C
  refine ⟨S,by omega,?_⟩
  intro i j k l agree
  rw [← rep i j, ← rep k l]
  have len (i : Fin n) (j : Fin m) : (oneEach i j).length = n+m := by simp [oneEach]
  apply Signed.eval_compare Eq C (n+m) _ _ (len i j) (len k l) (fun g _ => Signed.preserves_eq g)
  intro z hz
  by_cases lt : z < n+m
  · exact agree ⟨z,lt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
  · rw [List.getD_eq_default _ _ (by rw [len]; omega),List.getD_eq_default _ _ (by rw [len]; omega)]

private theorem positive_tally (g : Gate) (op : g.op = .not) (gs : List Gate) (mem : g ∈ gs) :
    0 < Signed.tally gs := by
  induction gs with
  | nil => simp at mem
  | cons a gs ih =>
    rcases List.mem_cons.mp mem with rfl|hr
    · simp [Signed.tally, Signed.cost,op]
    · have h := ih hr
      change 0 < (gs.map Signed.cost).sum at h
      simp only [Signed.tally,List.map_cons,List.sum_cons]
      omega

theorem mono_of_zero (C : Circuit) (fan : FanInTwo C) (zero : PEqualNP.NotBracket.notCount C = 0) :
    Monotone2 C := by
  intro g hg
  refine ⟨?_,(fan g hg).2⟩
  have no : g.op ≠ .not := by
    intro eq
    have pos := positive_tally g eq C.gates hg
    rw [Signed.tally_eq,zero] at pos
    omega
  have ops := (fan g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ops ⊢
  exact ops.elim Or.inl (fun h => Or.inr (h.resolve_right no))

theorem floor_of_cases {n m : Nat} (A : Fin n → Fin m → Bool) (k : Nat)
    (signedBound : ∀ S : Finset (Fin (n+m)), Agrees A S → k ≤ S.card)
    (monoBound : k+1 ≤ (RepReads.forcedL A).card + (RepReads.forcedR A).card)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents A C) : k ≤ C.size := by
  by_cases zero : PEqualNP.NotBracket.notCount C = 0
  · have h := RepReads.reads_le (s:=C.size) A ⟨C,mono_of_zero C fan zero,le_rfl,rep⟩
    omega
  · obtain ⟨S,hs,sa⟩ := exists_support A C fan rep (by omega)
    exact (signedBound S sa).trans hs

end MatrixSignedSupport

namespace MatrixSignedSupport.Tight
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents Signed

/-- A positive sign means that truth can only rise. -/
def direction (sign x y : Bool) : Prop :=
  if sign then (x = true → y = true) else (y = true → x = true)

def ordered (s : ℕ → Bool) (W : Finset ℕ) (x y : List Bool) : Prop :=
  ∀ i ∈ W, direction (s i) (x.getD i false) (y.getD i false)

def argSign (g : Gate) (s : Bool) := match g.op with | .not => !s | _ => s

private theorem eval_gate (g : Gate)
    (ok : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (s : Bool) (u v : ℕ → Bool)
    (rel : ∀ j ∈ argsOf g, direction (argSign g s) (u j) (v j)) :
    direction s (g.op.eval (g.inputs.map u)) (g.op.eval (g.inputs.map v)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ok
  rcases ok with a|a|a
  · cases s <;> simp only [argsOf,argSign,a,reduceCtorEq,if_false,direction,
      Bool.false_eq_true, Bool.true_eq_false, if_true, GateOp.eval,
      List.all_map,List.all_eq_true,Function.comp_apply,id] at rel ⊢ <;>
      exact fun h i hi => rel i hi (h i hi)
  · cases s <;> simp only [argsOf,argSign,a,reduceCtorEq,if_false,direction,
      Bool.false_eq_true, Bool.true_eq_false, if_true, GateOp.eval,
      List.any_map,List.any_eq_true,Function.comp_apply,id] at rel ⊢ <;>
      rintro ⟨i,hi,yes⟩ <;> exact ⟨i,hi,rel i hi yes⟩
  · cases he : g.inputs with
    | nil => cases s <;> simp [direction,he]
    | cons j js =>
      have h := rel j (by simp [argsOf,a,he])
      cases s <;> cases eu : u j <;> cases ev : v j <;>
        simp_all [argSign,direction,GateOp.eval]

private theorem apart (n : ℕ) (g : Gate) (W : Finset ℕ) (hit : n ∈ W)
    (fan : g.inputs.length ≤ 2) (tight : (before n g W).card = W.card + fee g) :
    Disjoint (W.erase n) (argsOf g).toFinset := by
  rw [before,if_pos hit] at tight
  have h := Finset.card_union_add_card_inter (W.erase n) (argsOf g).toFinset
  have e := Finset.card_erase_of_mem hit
  have p := Finset.card_pos.mpr ⟨n,hit⟩
  have a := (List.toFinset_card_le (argsOf g)).trans (args_count g fan)
  apply Finset.disjoint_left.mpr
  intro j hj ha
  have pos := Finset.card_pos.mpr ⟨j,Finset.mem_inter.mpr ⟨hj,ha⟩⟩
  omega

private theorem step (n : ℕ) (g : Gate) (W : Finset ℕ) (s : ℕ → Bool)
    (fan : g.inputs.length ≤ 2)
    (ok : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp))
    (tight : (before n g W).card = W.card + fee g) :
    ∃ a : ℕ → Bool, ∀ u v : List Bool, u.length=n → v.length=n →
      ordered a (before n g W) u v → ordered s W (pushBool u g) (pushBool v g) := by
  by_cases hit : n ∈ W
  · let a : ℕ → Bool := fun j => if j ∈ argsOf g then argSign g (s n) else s j
    refine ⟨a,?_⟩
    intro u v hu hv h i hi
    by_cases eq : i=n
    · subst i
      have r := eval_gate g ok (s n) (fun j => u.getD j false) (fun j => v.getD j false) (by
        intro j hj
        have atj := h j (by rw [before,if_pos hit]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr hj))
        simpa only [a,if_pos hj] using atj)
      change direction (s n) ((_ ++ [_]).getD n false) ((_ ++ [_]).getD n false)
      simpa only [RepReads.getD_snoc,hu,hv,if_pos rfl] using r
    · have ere : i ∈ W.erase n := Finset.mem_erase.mpr ⟨eq,hi⟩
      have ni : i ∉ argsOf g := fun hi' =>
        (Finset.disjoint_left.mp (apart n g W hit fan tight)) ere (List.mem_toFinset.mpr hi')
      have old := h i (by rw [before,if_pos hit]; exact Finset.mem_union_left _ ere)
      change direction (s i) ((_ ++ [_]).getD i false) ((_ ++ [_]).getD i false)
      rw [snoc_other _ _ _ (hu.symm ▸ eq),snoc_other _ _ _ (hv.symm ▸ eq)]
      simpa only [a,if_neg ni] using old
  · refine ⟨s,?_⟩
    intro u v hu hv h i hi
    have ne : i≠n := fun e => hit (e ▸ hi)
    change direction (s i) ((_ ++ [_]).getD i false) ((_ ++ [_]).getD i false)
    rw [snoc_other _ _ _ (hu.symm ▸ ne),snoc_other _ _ _ (hv.symm ▸ ne)]
    exact h i (by simpa [before,hit] using hi)

private theorem budget (n : ℕ) (gs : List Gate) (W : Finset ℕ)
    (fan : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    (backwards n gs W).card ≤ W.card + (gs.map fee).sum := by
  induction gs generalizing n with
  | nil => simp [backwards]
  | cons g gs ih =>
    have rem := ih (n+1) (fun a ha => fan a (by simp [ha]))
    have hd := before_card n g (backwards (n+1) gs W) (fan g (by simp))
    simp only [backwards,List.map_cons,List.sum_cons]
    omega

theorem pull (n : ℕ) (gs : List Gate) (W : Finset ℕ) (s : ℕ → Bool)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (tight : (backwards n gs W).card = W.card + (gs.map fee).sum) :
    ∃ a : ℕ → Bool, ∀ u v : List Bool, u.length=n → v.length=n →
      ordered a (backwards n gs W) u v → ordered s W (gs.foldl pushBool u) (gs.foldl pushBool v) := by
  induction gs generalizing n with
  | nil => exact ⟨s,fun _ _ _ _ h => h⟩
  | cons g gs ih =>
    have tailfan := fun (t : Gate) (ht : t∈gs) => fan t (List.mem_cons_of_mem _ ht)
    have head := fan g List.mem_cons_self
    let T := backwards (n+1) gs W
    have small : T.card ≤ W.card+(gs.map fee).sum := budget _ gs W (fun t ht => (tailfan t ht).2)
    have hd := before_card n g T head.2
    change (before n g T).card = W.card + (fee g + (gs.map fee).sum) at tight
    obtain ⟨b,hb⟩ := ih (n+1) tailfan (by change T.card = _; omega)
    obtain ⟨a,ha⟩ := step n g T b head.2 head.1 (by omega)
    refine ⟨a,?_⟩
    intro u v hu hv h
    apply hb (pushBool u g) (pushBool v g) (by simp [pushBool,hu]) (by simp [pushBool,hv])
    exact ha u v hu hv h

theorem unate (n : ℕ) (C : Circuit) (fan : FanInTwo C)
    (tight : (support n C).card = binaryCount C + 1) :
    ∃ a : ℕ → Bool, ∀ u v : List Bool, u.length=n → v.length=n →
      ordered a (support n C) u v → C.eval u = true → C.eval v = true := by
  obtain ⟨a,ha⟩ := pull n C.gates {C.output} (fun _ => true) fan
    (by simpa [support,binaryCount,Nat.add_comm] using tight)
  exact ⟨a,fun u v hu hv h => ha u v hu hv h C.output (by simp)⟩

end MatrixSignedSupport.Tight
