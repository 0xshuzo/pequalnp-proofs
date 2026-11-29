import PEqualNP.Defs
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
  simp [l,r,b1,a1,h1,h2]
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
end PEqualNP.Outside.L_meta_18619.Transfer
