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
def ids : List (Fin 21) := [8,0,0,0,0,1,2,3,4,5,0,6,7,9,0,20,19,18,17,16,15,14,13,12,11,10]

def raw (k : Fin 26) : Fin 21 := ids.getD k.val 0
def wide (k : Fin 27) : Fin 21 := (ids ++ [0]).getD k.val 0
def R (k : Fin 27) := some (wide k)
theorem listRaw : List.ofFn raw = ids := by decide +kernel
theorem listWide : List.ofFn wide = ids ++ [0] := by decide +kernel
theorem boardEq (x : Fin 21 → Bool) :
    List.ofFn (liftIn R x) = List.ofFn (fun k => x (raw k)) ++ [x (raw 1) || x (raw 2)] := by
  have a : List.ofFn (liftIn R x) = (List.ofFn wide).map x := by rw [List.map_ofFn];rfl
  have b : List.ofFn (fun k => x (raw k)) = (List.ofFn raw).map x := by rw [List.map_ofFn];rfl
  rw [a,b,listWide,listRaw]
  have h1 : raw 1=0 := by decide
  have h2 : raw 2=0 := by decide
  simp [h1,h2]

def flag (p l : Fin 13) : Prop :=
  p∈([0,3,5,6,7,8,9,11,12]:List (Fin 13)) ∧ l≠1 ∧ (p=l ∨ p=l+1 ∨ p=l+3 ∨ p=l+9)
instance (p l : Fin 13) : Decidable (flag p l) := by unfold flag;infer_instance
def W (p : Fin 13) := raw (Fin.castAdd 13 p)
def Z (l : Fin 13) := raw (Fin.natAdd 13 l)
def Edge (u v : Fin 21) : Prop := ∃p l,flag p l ∧ ((u=W p ∧ v=Z l) ∨ (u=Z l ∧ v=W p))
def RefSem (C : Circuit) := ∀ x : Fin 26 → Bool,
  C.eval (List.ofFn x ++ [x 1 || x 2])=true ↔
  ∃p l,flag p l ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true
theorem samePrice {C : Circuit} (hc : PEqualNP.TopForm.IsAO2 27 C) (rep : RefSem C) :
    ∃ D : Circuit, D.size=C.size ∧ Monotone2 D ∧
      ∀ x : Fin 21 → Bool, D.eval (List.ofFn x)=true ↔ ∃ u v,Edge u v ∧ x u=true ∧ x v=true := by
  refine ⟨reindex R C,by simp [reindex,Circuit.size],reindex_mono R C ?_,?_⟩
  · intro g hg
    have a := hc.1 g hg
    have b := hc.2.2 g hg
    exact ⟨by simpa using a,by omega⟩
  · intro x
    rw [reindex_eval,boardEq,rep]
    constructor
    · rintro ⟨p,l,hp,ha,hb⟩
      exact ⟨W p,Z l,⟨p,l,hp,Or.inl ⟨rfl,rfl⟩⟩,ha,hb⟩
    · rintro ⟨u,v,⟨p,l,hp,h|h⟩,ha,hb⟩
      · rcases h with ⟨rfl,rfl⟩
        exact ⟨p,l,hp,ha,hb⟩
      · rcases h with ⟨rfl,rfl⟩
        exact ⟨p,l,hp,hb,ha⟩
end PEqualNP.Outside.L_meta_18619.Transfer
