import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18619.Suffix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Term := List (Fin 27)
abbrev Form := List Term
abbrev Instr := Bool × Nat × Nat
def prod (a b : Form) : Form := a.flatMap (fun u => b.map (u++·))
def value (x : Fin 27 → Bool) (a : Form) := a.any (fun u => u.all x)
theorem prod_value (x : Fin 27 → Bool) (a b : Form) :
    value x (prod a b) = (value x a && value x b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [value,prod,List.any_eq_true,List.mem_flatMap,List.mem_map,List.all_append,Bool.and_eq_true]
  constructor
  · rintro ⟨t,⟨u,hu,v,hv,rfl⟩,h⟩
    have both : u.all x = true ∧ v.all x = true := by simpa only [List.all_append,Bool.and_eq_true] using h
    obtain ⟨h1,h2⟩ := both
    exact ⟨⟨u,hu,h1⟩,v,hv,h2⟩
  · rintro ⟨⟨u,hu,h1⟩,v,hv,h2⟩
    exact ⟨u++v,⟨u,hu,v,hv,rfl⟩,by simp [h1,h2]⟩

def gate (i : Instr) : Gate := ⟨if i.1 then .or else .and,[i.2.1,i.2.2]⟩
def produce (A : List Form) (i : Instr) : List Form :=
  let a := A.getD i.2.1 []
  let b := A.getD i.2.2 []
  A ++ [if i.1 then a++b else prod a b]
def sem (x : Fin 27 → Bool) (A : List Form) := A.map (value x)
theorem get_sem (x : Fin 27 → Bool) (A : List Form) (k : Nat) :
    (sem x A).getD k false = value x (A.getD k []) := by
  simp only [sem,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases A[k]? <;> rfl
theorem eval_fold (x : Fin 27 → Bool) (s : List Instr) (A : List Form) :
    (s.map gate).foldl (fun w (g : Gate) => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)])
       (sem x A) = sem x (s.foldl produce A) := by
  induction s generalizing A with
  | nil => rfl
  | cons i s ih =>
    rcases i with ⟨b,a,c⟩
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,←ih (produce A (b,a,c))]
    congr 1
    cases b <;> simp [produce,gate,sem,List.map_append,GateOp.eval,value,prod_value,List.any_append,get_sem]
    · change ((A[a]?.map (value x)).getD false && (A[c]?.map (value x)).getD false) =
          value x (prod (A[a]?.getD []) (A[c]?.getD []))
      rw [prod_value]
      cases A[a]? <;> cases A[c]? <;> rfl
    · change ((A[a]?.map (value x)).getD false || (A[c]?.map (value x)).getD false) =
          (value x (A[a]?.getD []) || value x (A[c]?.getD []))
      cases A[a]? <;> cases A[c]? <;> rfl
def layout : List Instr := [(true,13,14),(true,27,18),(true,28,24),(false,1,29),(true,14,15),(true,31,19),(true,32,25),(false,2,33),(true,14,16),(true,35,17),(true,36,21),(false,4,37),(true,14,20),(true,39,22),(true,40,23),(false,10,41),(true,26,30),(true,43,34),(true,44,38),(true,45,42)]
def C : Circuit := ⟨layout.map gate,46⟩
def raw : List Form := (List.finRange 27).map (fun i => [[i]])
def form (k : Nat) := (layout.foldl produce raw).getD k []
theorem read_form (x : Fin 27 → Bool) (k : Nat) :
    (C.wires (List.ofFn x)).getD k false = value x (form k) := by
  have h : sem x raw = List.ofFn x := by simp [sem,raw,value,List.finRange,List.map_ofFn]
  unfold Circuit.wires C
  rw [←h,eval_fold]
  exact get_sem x _ k


def inc (p l : Fin 13) := p=l ∨ p=l+1 ∨ p=l+3 ∨ p=l+9
def proj (p : Fin 26) : Fin 27 := ⟨p.val,by omega⟩
def pair (p l : Fin 13) : Term := [proj (Fin.castAdd 13 p),proj (Fin.natAdd 13 l)]
def off (p l : Fin 13) := p∈([1,2,4,10] : List (Fin 13)) ∧ inc p l
instance (p l : Fin 13) : Decidable (off p l) := by unfold off inc;infer_instance
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem labels (t : Term) : t∈form 46 ↔ t=[26] ∨ ∃p l,off p l ∧ t=pair p l := by
  have f : (form 46).all (fun t => decide (t=[26] ∨ ∃p l,off p l ∧ t=pair p l))=true := by decide +kernel
  have r : ∀ p l,off p l → pair p l∈form 46 := by decide +kernel
  constructor
  · intro h;exact of_decide_eq_true (List.all_eq_true.mp f t h)
  · rintro (rfl | ⟨p,l,h,rfl⟩)
    · decide +kernel
    · exact r p l h
theorem exactEval (x : Fin 27 → Bool) :
    C.eval (List.ofFn x)=true ↔ x 26=true ∨
      ∃p l,off p l ∧ x (proj (Fin.castAdd 13 p))=true ∧ x (proj (Fin.natAdd 13 l))=true := by
  change (C.wires (List.ofFn x)).getD 46 false=true ↔ _
  rw [read_form]
  change (form 46).any (fun t=>t.all x)=true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t,ht,hx⟩
    rcases (labels t).mp ht with rfl|⟨p,l,h,rfl⟩
    · exact Or.inl (by simpa using hx)
    · exact Or.inr ⟨p,l,h,by simpa [pair] using hx⟩
  · rintro (h|⟨p,l,e,hp,hl⟩)
    · exact ⟨[26],(labels _).mpr (Or.inl rfl),by simp [h]⟩
    · exact ⟨pair p l,(labels _).mpr (Or.inr ⟨p,l,e,rfl⟩),by simpa only [pair,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] using And.intro hp hl⟩
end PEqualNP.Outside.L_meta_18619.Suffix
namespace PEqualNP.Outside.L_meta_18619.Transfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_snoc_gt (L : List Bool) (a : Bool) (w : ℕ) (h : L.length < w) :
    (L ++ [a]).getD w false = false := by
  rw [List.getD_eq_default]; simp; omega

section Reindex
variable {m n : Nat}

def liftIn (r : Fin n → Option (Fin m)) (x : Fin m → Bool) (w : Fin n) :=
  (r w).elim false x

def ref (r : Fin n → Option (Fin m)) (bound v : Nat) : Nat :=
  if h : v < n then (r ⟨v,h⟩).elim (m+bound+1) Fin.val else m+(v-n)

def rewriteGate (rr : Nat → Nat) (g : Gate) : Gate := ⟨g.op,g.inputs.map rr⟩

def reindex (r : Fin n → Option (Fin m)) (C : Circuit) : Circuit :=
  let rr := ref r C.size
  ⟨C.gates.map (rewriteGate rr),rr C.output⟩

theorem ref_next (r : Fin n → Option (Fin m)) (cap k : Nat) (hk : k ≤ cap) (i : Nat) :
    ref r cap i = m+k ↔ i=n+k := by
  by_cases h : i<n
  · simp only [ref,dif_pos h]
    cases e : r ⟨i,h⟩ with
    | none => simp only [Option.elim_none]; omega
    | some j => simp only [Option.elim_some]; have := j.isLt; omega
  · simp only [ref,dif_neg h]; omega

theorem snoc_off (w : List Bool) (b : Bool) (i : Nat) (hn : i ≠ w.length) :
    (w ++ [b]).getD i false = w.getD i false := by
  by_cases lt : i<w.length
  · exact getD_snoc_lt w b i lt
  · rw [getD_snoc_gt w b i (by omega), List.getD_eq_default _ _ (by omega)]

theorem fold_ref (r : Fin n → Option (Fin m)) (cap : Nat) (gs : List Gate) (A B : List Bool)
    (k : Nat) (ha : A.length=n+k) (hb : B.length=m+k)
    (hlen : k+gs.length≤cap) (eq : ∀ i,A.getD i false = B.getD (ref r cap i) false) :
    ∀ i,(wf gs A).getD i false =
      (wf (gs.map (rewriteGate (ref r cap))) B).getD (ref r cap i) false := by
  induction gs generalizing k A B with
  | nil => exact eq
  | cons g gs ih =>
    let v := g.op.eval (g.inputs.map (fun i => A.getD i false))
    have hg : (rewriteGate (ref r cap) g).op.eval ((rewriteGate (ref r cap) g).inputs.map
        (fun i => B.getD i false)) = v := by
      simp only [rewriteGate,List.map_map,Function.comp_def,v,eq]
    simp only [List.map_cons,wf,List.foldl_cons] at ⊢
    change ∀ i, (wf gs (A++[v])).getD i false = (wf (gs.map (rewriteGate (ref r cap)))
      (B++[(rewriteGate (ref r cap) g).op.eval ((rewriteGate (ref r cap) g).inputs.map
        fun j => B.getD j false)])).getD (ref r cap i) false
    rw [hg]
    apply ih (A++[v]) (B++[v]) (k+1) (by simp [ha]; omega) (by simp [hb]; omega)
      (by simp at hlen; omega)
    intro i
    have hit := ref_next r cap k (by simp at hlen; omega) i
    by_cases hi : i=n+k
    · have hi' : i=A.length := hi.trans ha.symm
      have hj : ref r cap i=B.length := (hit.mpr hi).trans hb.symm
      rw [hi',getD_snoc_eq]
      rw [← hi',hj,getD_snoc_eq]
    · rw [snoc_off _ _ _ (by omega),snoc_off _ _ _ (fun e => hi (hit.mp (e.trans hb))),eq]

theorem reindex_eval (r : Fin n → Option (Fin m)) (C : Circuit) (x : Fin m → Bool) :
    (reindex r C).eval (List.ofFn x) = C.eval (List.ofFn (liftIn r x)) := by
  symm
  apply fold_ref r C.size C.gates _ _ 0 (by simp) (by simp) (by simp [Circuit.size])
  intro i
  by_cases hi : i<n
  · simp only [ref,dif_pos hi,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos hi,Option.getD_some,liftIn]
    cases h : r ⟨i,hi⟩ with
    | some j => simp [j.isLt]
    | none =>
      have hb : ¬ m + C.size + 1 < m := by omega
      simp [Option.elim,h,hb]
  · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp [ref,hi])]
theorem reindex_mono (r : Fin n → Option (Fin m)) (C : Circuit) (mc : Monotone2 C) :
    Monotone2 (reindex r C) := by
  intro g hg
  obtain ⟨h,hm,rfl⟩ := List.mem_map.mp hg
  simpa [rewriteGate] using mc h hm
end Reindex
theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

def flag (p l : Fin 13) : Prop :=
  p∈([0,3,5,6,7,8,9,11,12]:List (Fin 13)) ∧ l≠1 ∧ (p=l ∨ p=l+1 ∨ p=l+3 ∨ p=l+9)
instance (p l : Fin 13) : Decidable (flag p l) := by unfold flag;infer_instance
def RefSem (C : Circuit) := ∀ x : Fin 26 → Bool,
  C.eval (List.ofFn x ++ [x 1 || x 2])=true ↔
  ∃p l,flag p l ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true
def table : List (Fin 26) := [0, 1, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]

def a (j : Fin 26) := table.getD j.val 0
def b (j : Fin 27) : Fin 26 := (table ++ [1]).getD j.val 0
def mp (j : Fin 27) := some (b j)
def base (C : Circuit) := reindex mp C
theorem inputBase (x : Fin 26 → Bool) :
    List.ofFn (liftIn mp x) = List.ofFn (fun k => x (a k)) ++ [x (a 1) || x (a 2)] := by
  have a1 : List.ofFn a=table := by decide +kernel
  have b1 : List.ofFn b=table++[1] := by decide +kernel
  have l : List.ofFn (liftIn mp x) = (List.ofFn b).map x := by rw [List.map_ofFn];rfl
  have r : List.ofFn (fun k => x (a k)) = (List.ofFn a).map x := by rw [List.map_ofFn];rfl
  have h1 : a 1=1 := by decide
  have h2 : a 2=1 := by decide
  rw [l,r,b1,a1,h1,h2]
  simp
def res (x : Fin 26 → Bool) := ∃ p l,flag p l ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true
instance (x : Fin 26 → Bool) : Decidable (res x) := by unfold res;infer_instance
theorem correctBase {C : Circuit} (h : RefSem C) (x : Fin 26 → Bool) :
    (base C).eval (List.ofFn x)=true ↔ res x := by
  rw [base,reindex_eval,inputBase,h]
  have keep : ∀ p l : Fin 13, flag p l → a (Fin.castAdd 13 p)=Fin.castAdd 13 p ∧
      a (Fin.natAdd 13 l)=Fin.natAdd 13 l := by decide +kernel
  constructor <;> rintro ⟨p,l,hf,hp,hl⟩
  · exact ⟨p,l,hf,by simpa only [(keep p l hf).1] using hp,by simpa only [(keep p l hf).2] using hl⟩
  · exact ⟨p,l,hf,by simpa only [(keep p l hf).1] using hp,by simpa only [(keep p l hf).2] using hl⟩
theorem sizeBase (C : Circuit) : (base C).size = C.size := by simp [base,reindex,Circuit.size]
theorem boundBase {C : Circuit} (lo : 27≤C.output) (hi : C.output<27+C.size) :
    (base C).output<26+(base C).size := by
  rw [sizeBase]
  change ref mp C.size C.output < _
  simp only [ref,dif_neg (by omega : ¬C.output<27)]
  omega
theorem monoBase {C : Circuit} (h : PEqualNP.TopForm.IsAO2 27 C) : Monotone2 (base C) :=
  reindex_mono mp C (fun g hg => ⟨by rcases h.1 g hg with e|e <;> simp [e], le_of_eq (h.2.2 g hg)⟩)

open PEqualNP.Outside.L_meta_18619
def port (D : Circuit) (hb : D.output < 26+D.size) (i : Fin 27) : Option (Fin (26+D.size)) :=
  some (if h : i.val<26 then ⟨i.val,by omega⟩ else ⟨D.output,hb⟩)
def ext (D : Circuit) (hb : D.output < 26+D.size) := reindex (port D hb) Suffix.C
def together (D : Circuit) (hb : D.output<26+D.size) : Circuit :=
  ⟨D.gates ++ (ext D hb).gates,(ext D hb).output⟩
theorem banklen (D : Circuit) (x : Fin 26 → Bool) :
    (D.wires (List.ofFn x)).length=26+D.size := by
  change (wf D.gates (List.ofFn x)).length=_
  rw [wf_len,List.length_ofFn];rfl
def bank (D : Circuit) (x : Fin 26 → Bool) (i : Fin (26+D.size)) := (D.wires (List.ofFn x)).getD i.val false
theorem ofbank (D : Circuit) (x : Fin 26 → Bool) : List.ofFn (bank D x) = D.wires (List.ofFn x) := by
  apply List.ext_getElem
  · rw [List.length_ofFn,banklen]
  · intro i hi hj
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hj
theorem rawRead (D : Circuit) (x : Fin 26 → Bool) (i : Fin 26) :
    (D.wires (List.ofFn x)).getD i.val false = x i := by
  change (wf D.gates (List.ofFn x)).getD i.val false = _
  rw [wf_keep _ _ _ (by simpa using i.isLt)]
  simp [List.getD_eq_getElem?_getD,i.isLt]
theorem prefixRead (D : Circuit) (hb : D.output<26+D.size) (x : Fin 26 → Bool) :
    (together D hb).eval (List.ofFn x) = Suffix.C.eval (List.ofFn (liftIn (port D hb) (bank D x))) := by
  rw [←reindex_eval]
  change (wf (D.gates ++ (ext D hb).gates) (List.ofFn x)).getD (ext D hb).output false =
    (wf (ext D hb).gates (List.ofFn (bank D x))).getD (ext D hb).output false
  rw [ofbank]
  simp [wf,Circuit.wires,List.foldl_append]
theorem monoTogether (D : Circuit) (hb : D.output<26+D.size) (hm : Monotone2 D) : Monotone2 (together D hb) := by
  have hs : Monotone2 Suffix.C := by
    intro g hg
    change g ∈ Suffix.layout.map Suffix.gate at hg
    obtain ⟨⟨b,i,j⟩,_,rfl⟩ := List.mem_map.mp hg
    cases b <;> simp [Suffix.gate]
  have he := reindex_mono (port D hb) Suffix.C hs
  intro g hg
  exact (List.mem_append.mp hg).elim (hm g) (he g)
theorem sizeTogether (D : Circuit) (hb : D.output<26+D.size) : (together D hb).size = D.size+20 := by
  change (D.gates ++ (Suffix.C.gates.map _)).length=_
  rw [List.length_append,List.length_map]
  rfl
def whole (x : Fin 26 → Bool) := ∃ p l : Fin 13, Suffix.inc p l ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true
theorem rows : ∀p l, Suffix.inc p l ↔ flag p l ∨ Suffix.off p l := by
  unfold Suffix.inc flag Suffix.off Suffix.inc
  decide +kernel
theorem assemble {C : Circuit} (ha : PEqualNP.TopForm.IsAO2 27 C) (lo : 27≤C.output)
    (hi : C.output<27+C.size) (rep : RefSem C) : ∃ D : Circuit, Monotone2 D ∧ D.size=C.size+20 ∧
        ∀x : Fin 26 → Bool, D.eval (List.ofFn x)=true ↔ whole x := by
  let D:=base C
  have hb := boundBase lo hi
  refine ⟨together D hb,monoTogether D hb (monoBase ha),(sizeTogether D hb).trans (by rw [show D.size=C.size from sizeBase C]),?_⟩
  intro x
  rw [prefixRead D hb,Suffix.exactEval]
  have z : liftIn (port D hb) (bank D x) 26 = D.eval (List.ofFn x) := by rfl
  have p (i : Fin 26) : liftIn (port D hb) (bank D x) (Suffix.proj i)=x i := by
    simpa only [liftIn,port,Suffix.proj,dif_pos i.isLt,Option.elim_some,bank] using rawRead D x i
  simp only [z,p,show D.eval (List.ofFn x)=true ↔ res x from correctBase rep x]
  constructor
  · rintro (⟨u,v,f,hu,hv⟩|⟨u,v,f,hu,hv⟩)
    · exact ⟨u,v,(rows _ _).mpr (Or.inl f),hu,hv⟩
    · exact ⟨u,v,(rows _ _).mpr (Or.inr f),hu,hv⟩
  · rintro ⟨u,v,h,hu,hv⟩
    rcases (rows _ _).mp h with e|e
    · exact Or.inl ⟨u,v,e,hu,hv⟩
    · exact Or.inr ⟨u,v,e,hu,hv⟩
theorem consequence (posted : (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit), x1.size ≤ (42 : ℕ) ∧ (27 : ℕ) ≤ x1.output ∧ x1.output < (27 : ℕ) + x1.size ∧ PEqualNP.TopForm.IsAO2 (27 : ℕ) x1 ∧ (∀ x2 ∈ x1.gates, x2.inputs.Nodup) ∧ ∀ (x2 : Fin (26 : ℕ) → Bool), x1.eval (List.ofFn x2 ++ [x2 (1 : Fin (26 : ℕ)) || x2 (2 : Fin (26 : ℕ))]) = Bool.true ↔ ∃ (x3 : Fin (13 : ℕ)) (x4 : Fin (13 : ℕ)), x3 ∈ [(0 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (5 : Fin (13 : ℕ)), (6 : Fin (13 : ℕ)), (7 : Fin (13 : ℕ)), (8 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ)), (11 : Fin (13 : ℕ)), (12 : Fin (13 : ℕ))] ∧ x4 ≠ (1 : Fin (13 : ℕ)) ∧ (x3 = x4 ∨ x3 = x4 + (1 : Fin (13 : ℕ)) ∨ x3 = x4 + (3 : Fin (13 : ℕ)) ∨ x3 = x4 + (9 : Fin (13 : ℕ))) ∧ x2 (Fin.castAdd (13 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (13 : ℕ) x4) = Bool.true)) :
    ∃D : Circuit, D.size≤62 ∧ Monotone2 D ∧ ∀x : Fin 26 → Bool, D.eval (List.ofFn x)=true ↔ whole x := by
  obtain ⟨C,hs,lo,hi,ao,_,hc⟩ := posted
  have rep : RefSem C := by
    intro x
    rw [hc]
    constructor
    · rintro ⟨p,l,hp,hl,he,a,b⟩; exact ⟨p,l,⟨hp,hl,he⟩,a,b⟩
    · rintro ⟨p,l,⟨hp,hl,he⟩,a,b⟩; exact ⟨p,l,hp,hl,he,a,b⟩
  obtain ⟨D,m,sz,ev⟩ := assemble ao lo hi rep
  exact ⟨D,by omega,m,ev⟩
end PEqualNP.Outside.L_meta_18619.Transfer
