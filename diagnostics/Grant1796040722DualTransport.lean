import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18928.Flow
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def sem_Edge {n : ℕ} (G : Fin n → Fin n → Prop) (x : Fin n → Bool) : Prop :=
  ∃ u v : Fin n, G u v ∧ x u = true ∧ x v = true
end PEqualNP.Outside.L_meta_18928.Flow
namespace Geometry5997
abbrev V := Fin 25
def adj : Array Nat := #[0x1410000,0x822000,0x1046000,0x8c000,0x11a000,0x234000,0x468000,0x8d0000,0x11a0000,0x340000,0x682000,0xd04000,0x1a08000,0x416,0x82c,0x1058,0xb1,0x162,0x2c4,0x588,0xb10,0x1620,0xc41,0x1882,0x1105]
def G (u v : V) := ((adj[u.val]?).getD 0).testBit v.val = true
instance (u v : V) : Decidable (G u v) := by unfold G; infer_instance
end Geometry5997
namespace PEqualNP.Outside.L_meta_18928.Affine
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_18928.Flow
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
def Inc (p : Fin 12) (l : Fin 13) := p.succ=l ∨ p.succ=l+1 ∨ p.succ=l+3 ∨ p.succ=l+9
instance (p : Fin 12) (l : Fin 13) : Decidable (Inc p l) := by unfold Inc; infer_instance
def target (x : Fin 25 → Bool) := ∃ p l, Inc p l ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 12 l)=true
def port (i : Fin 25) : Option (Fin 25) := ([some 24,some 23,some 22,some 21,some 20,some 19,some 18,some 17,some 16,some 15,some 14,some 13,some 0,some 12,some 11,some 10,some 9,some 8,some 7,some 6,some 5,some 4,some 3,some 2,some 1] : List (Option (Fin 25))).getD i.val none

set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
theorem edgePorts : ∀ u v : Fin 25, Geometry5997.G u v ↔
    ∃ p l, Inc p l ∧ ((port (Fin.castAdd 13 p)=some u ∧ port (Fin.natAdd 12 l)=some v) ∨
                        (port (Fin.castAdd 13 p)=some v ∧ port (Fin.natAdd 12 l)=some u)) := by decide +kernel
theorem onPort (x : Fin 25 → Bool) (i : Fin 25) :
    liftIn port x i = true ↔ ∃ j, port i=some j ∧ x j=true := by
  cases h : port i <;> simp [liftIn,h]
theorem liftCorrect (x : Fin 25 → Bool) : target (liftIn port x) ↔ sem_Edge Geometry5997.G x := by
  constructor
  · rintro ⟨p,l,e,hp,hl⟩
    obtain ⟨u,hu,xu⟩ := (onPort x _).mp hp
    obtain ⟨v,hv,xv⟩ := (onPort x _).mp hl
    exact ⟨u,v,(edgePorts _ _).mpr ⟨p,l,e,Or.inl ⟨hu,hv⟩⟩,xu,xv⟩
  · rintro ⟨u,v,e,xu,xv⟩
    obtain ⟨p,l,adj,⟨hp,hl⟩|⟨hp,hl⟩⟩ := (edgePorts _ _).mp e
    · exact ⟨p,l,adj,(onPort _ _).mpr ⟨u,hp,xu⟩,(onPort _ _).mpr ⟨v,hl,xv⟩⟩
    · exact ⟨p,l,adj,(onPort _ _).mpr ⟨v,hp,xv⟩,(onPort _ _).mpr ⟨u,hl,xu⟩⟩
theorem conditional43
    (L : ∀ (C : Circuit), Monotone2 C → (∀x,C.eval (List.ofFn x)=true ↔ sem_Edge Geometry5997.G x) → 44≤C.size)
    (D : Circuit) (hm : Monotone2 D) (corr : ∀x, D.eval (List.ofFn x)=true ↔ target x) : 44≤D.size := by
  have h := L (reindex port D) (reindex_mono port D hm)
    (fun x => (by rw [reindex_eval,corr,liftCorrect] : (reindex port D).eval (List.ofFn x)=true ↔ sem_Edge Geometry5997.G x))
  simpa [reindex,Circuit.size] using h
theorem factor43
    (L : ∀ (C : Circuit), Monotone2 C → (∀x,C.eval (List.ofFn x)=true ↔ sem_Edge Geometry5997.G x) → 44≤C.size)
    (D : Circuit) (p q : Nat) (hm : Monotone2 D)
    (corr : ∀ x : Fin 25 → Bool, ((D.wires (List.ofFn x)).getD p false && (D.wires (List.ofFn x)).getD q false)=true ↔ target x) :
    43≤D.size := by
  let C : Circuit := ⟨D.gates++[⟨.and,[p,q]⟩],25+D.size⟩
  have mc : Monotone2 C := by
    intro g hg
    rcases List.mem_append.mp hg with h|h
    · exact hm _ h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨Or.inl rfl,Nat.le_refl 2⟩
  have regs (x : Fin 25 → Bool) : (D.wires (List.ofFn x)).length = 25+D.size := by
    have lens : ∀ (gs : List Gate) (w : List Bool), (wf gs w).length = w.length + gs.length := by
      intro gs; induction gs with
      | nil => intro w; simp [wf]
      | cons g gs ih =>
        intro w; change (wf gs (w ++ [_])).length=_
        rw [ih]; simp <;> omega
    simpa [wf,Circuit.wires,Circuit.size] using lens D.gates (List.ofFn x)
  have here (x : Fin 25 → Bool) : C.eval (List.ofFn x)=true ↔ target x := by
    change ((D.gates++_).foldl _ (List.ofFn x)).getD (25+D.size) false=true ↔ _
    rw [List.foldl_append]
    change ((D.wires (List.ofFn x))++[_]).getD (25+D.size) false=true ↔ _
    rw [←regs,getD_snoc_eq]
    change (((D.wires (List.ofFn x)).getD p false) && (((D.wires (List.ofFn x)).getD q false) && true))=true ↔ _
    rw [Bool.and_true]
    exact corr x
  have lo := conditional43 L C mc here
  have len : C.size=D.size+1 := by simp [C,Circuit.size]
  omega
end PEqualNP.Outside.L_meta_18928.Affine
