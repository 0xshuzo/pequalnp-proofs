import PEqualNP.Defs
namespace PlaneOrdered
open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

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

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_snoc_gt (L : List Bool) (a : Bool) (w : ℕ) (h : L.length < w) :
    (L ++ [a]).getD w false = false := by
  rw [List.getD_eq_default]; simp; omega

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List ℕ)
    (U V : List Bool) (h : ∀ i, U.getD i false = true → V.getD i false = true) :
    op.eval (ins.map fun i => U.getD i false) = true →
    op.eval (ins.map fun i => V.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id]
    exact fun hall i hi => h i (hall i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id]
    exact fun ⟨i, hi, hv⟩ => ⟨i, hi, h i hv⟩

theorem ofFn_mono (n : ℕ) (x y : Fin n → Bool) (hxy : ∀ v : Fin n, x v = true → y v = true)
    (w : ℕ) : (List.ofFn x).getD w false = true → (List.ofFn y).getD w false = true := by
  by_cases hw : w < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some]
    exact hxy ⟨w, hw⟩
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp


theorem mono2 (gs : List Gate)
    (hleg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ U V : List Bool, U.length = V.length →
      (∀ i, U.getD i false = true → V.getD i false = true) →
      ∀ i, (wf gs U).getD i false = true → (wf gs V).getD i false = true := by
  induction gs with
  | nil => intro U V _ h i; exact h i
  | cons g gs ih =>
    intro U V hlen h i
    have hg := (hleg g (by simp)).1
    have := ih (fun g' hg' => hleg g' (by simp [hg']))
      (U ++ [g.op.eval (g.inputs.map fun i => U.getD i false)])
      (V ++ [g.op.eval (g.inputs.map fun i => V.getD i false)]) (by simp [hlen]) (by
        intro t
        rcases Nat.lt_trichotomy t U.length with ht | ht | ht
        · rw [getD_snoc_lt _ _ _ ht, getD_snoc_lt _ _ _ (by omega)]; exact h t
        · subst ht
          rw [getD_snoc_eq]
          have e2 := getD_snoc_eq V (g.op.eval (g.inputs.map fun i => V.getD i false))
          rw [← hlen] at e2
          rw [e2]
          exact eval_mono g.op hg g.inputs U V h
        · rw [getD_snoc_gt _ _ _ ht]; intro hf; exact absurd hf (by simp)) i
    simpa [wf] using this

theorem cmono (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (n : ℕ)
    (x y : Fin n → Bool) (hxy : x ≤ y) :
    C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  intro h
  have h' : (wf C.gates (List.ofFn x)).getD C.output false = true := h
  exact mono2 C.gates (fun g hg => ⟨by
      rcases (hC g hg).1 with h | h
      · exact Or.inl h
      · exact Or.inr h, (hC g hg).2⟩) (List.ofFn x) (List.ofFn y) (by simp)
    (fun i => ofFn_mono n x y (fun v hv => by
      have := hxy v
      rw [Bool.le_iff_imp] at this
      exact this hv) i) C.output h'

theorem ordered (n : ℕ) (D : Circuit) (h : PEqualNP.TopForm.IsAO2 n D) (w : ℕ) :
    Monotone (fun x : Fin n → Bool => (D.wires (List.ofFn x)).getD w false) := by
  let C : Circuit := ⟨D.gates,w⟩
  have hm : PEqualNP.MetaComplexity.Monotone2 C := by
    intro g hg
    exact ⟨h.1 g hg,by have eq := h.2.2 g hg; omega⟩
  intro x y hxy
  apply Bool.le_iff_imp.mpr
  exact cmono C hm n x y hxy

end PlaneOrdered

namespace Promise17245
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V := Fin 13
abbrev W := Fin 26
def Inc (p l : V) := (p.val+l.val)%13 ∈ ([0,1,3,9] : List Nat)
instance (p l : V) : Decidable (Inc p l) := by unfold Inc; infer_instance
def vec (X Y : Finset V) (i : W) : Bool :=
  if i.val<13 then decide (Fin.ofNat 13 i.val∈X) else decide (Fin.ofNat 13 i.val∈Y)
def pts (x : W → Bool) := Finset.univ.filter fun p : V => x (Fin.castAdd 13 p)=true
def lns (x : W → Bool) := Finset.univ.filter fun l : V => x (Fin.natAdd 13 l)=true
theorem rebuild (x : W → Bool) : vec (pts x) (lns x)=x := by
  funext i
  unfold vec
  split <;> rename_i hi
  · have eq : Fin.castAdd 13 (Fin.ofNat 13 i.val) = i := Fin.ext (by change i.val%13=i.val; omega)
    simp [pts]
    exact congrArg x eq
  · have eq : Fin.natAdd 13 (Fin.ofNat 13 i.val) = i := Fin.ext (by change 13+i.val%13=i.val; have := i.isLt; omega)
    simp only [lns,Finset.mem_filter,Finset.mem_univ,true_and,eq]
    cases x i <;> rfl
end Promise17245

namespace Plane
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V := Fin 13
abbrev Board := Finset V × Finset V
def Inc (p l : V) := (p.val+l.val)%13 ∈ ([0,1,3,9] : List Nat)
def independent (z : Board) := ∀ p ∈ z.1, ∀ l ∈ z.2, ¬Inc p l
def hit (z : Board) := ∃ p ∈ z.1, ∃ l ∈ z.2, Inc p l
def vec (z : Board) (i : Fin 26) : Bool :=
  if i.val<13 then decide (Fin.ofNat 13 i.val ∈ z.1) else decide (Fin.ofNat 13 i.val ∈ z.2)
def tap (C : Circuit) (i : Nat) (z : Board) := (C.wires (List.ofFn (vec z))).getD i false
theorem isInd {z : Board} : independent z ↔ ¬hit z := by
  constructor
  · rintro h ⟨p,hp,l,hl,ed⟩
    exact h p hp l hl ed
  · intro h p hp l hl ed
    exact h ⟨p,hp,l,hl,ed⟩
theorem tapMono {C : Circuit} (hc : Monotone2 C) (i : Nat) {z w : Board} (h : z ≤ w) :
    tap C i z=true → tap C i w=true := by
  apply PlaneOrdered.cmono (⟨C.gates,i⟩ : Circuit) hc 26
  intro j
  by_cases hj : j.val<13
  · simp only [vec,hj,if_true,Bool.le_iff_imp,decide_eq_true_eq]
    exact fun hx => h.1 hx
  · simp only [vec,hj,if_false,Bool.le_iff_imp,decide_eq_true_eq]
    exact fun hx => h.2 hx
def positives (C : Circuit) (i j : Nat) := ∀ p l : V, Inc p l →
  tap C i ({p},{l})=true ∧ tap C j ({p},{l})=true
def negatives (C : Circuit) (i j : Nat) := ∀ z, Maximal independent z →
  tap C i z=false ∨ tap C j z=false
def exactPair (C : Circuit) (i j : Nat) := ∀ z, (tap C i z=true ∧ tap C j z=true) ↔ hit z
def dirty (C : Circuit) (i : Nat) := ∃ z, independent z ∧ tap C i z=true
def splitAt (C : Circuit) (i j : Nat) := ∃ z, Maximal independent z ∧ tap C i z=true ∧ tap C j z=false
theorem pair_exact {C : Circuit} {i j} (hc : Monotone2 C) :
    (positives C i j ∧ negatives C i j) ↔ exactPair C i j := by
  constructor
  · rintro ⟨hp,hn⟩ z
    constructor
    · rintro ⟨hi,hj⟩
      by_contra he
      obtain ⟨w,hw,hm⟩ := Finite.exists_le_maximal (p:=independent) (isInd.mpr he)
      have a := tapMono hc i hw hi
      have b := tapMono hc j hw hj
      rcases hn w hm with h | h <;> simp_all
    · rintro ⟨p,hp',l,hl',e⟩
      have hz : (({p},{l}) : Board) ≤ z := ⟨Finset.singleton_subset_iff.mpr hp', Finset.singleton_subset_iff.mpr hl'⟩
      exact ⟨tapMono hc i hz (hp p l e).1,tapMono hc j hz (hp p l e).2⟩
  · intro e
    constructor
    · intro p l h
      exact (e _).mpr ⟨p,by simp,l,by simp,h⟩
    · intro z hm
      cases a : tap C i z
      · exact Or.inl rfl
      · right
        cases b : tap C j z
        · rfl
        · exact (isInd.mp hm.1 ((e z).mp ⟨a,b⟩)).elim
theorem split_dirty {C : Circuit} {i j} (hc : Monotone2 C) (ex : exactPair C i j) :
    splitAt C i j ↔ dirty C i := by
  constructor
  · rintro ⟨z,hz,h,_⟩
    exact ⟨z,hz.1,h⟩
  · rintro ⟨z,hz,h⟩
    obtain ⟨w,hw,hm⟩ := Finite.exists_le_maximal (p:=independent) hz
    have a := tapMono hc i hw h
    refine ⟨w,hm,a,?_⟩
    cases b : tap C j w
    · rfl
    · exact (isInd.mp hm.1 ((ex w).mp ⟨a,b⟩)).elim
theorem upperFace {C : Circuit} {i j : Nat} (ex : exactPair C i j) (hc : Monotone2 C)
    {z : Board} (hz : Maximal independent z) (hi : tap C i z=true) {w : Board} (hw : z ≤ w) :
    tap C j w=true ↔ z ≠ w := by
  have ai := tapMono hc i hw hi
  constructor
  · intro aj heq
    subst w
    exact isInd.mp hz.1 ((ex z).mp ⟨hi,aj⟩)
  · intro h
    suffices how : hit w from ((ex w).mpr how).2
    by_contra hn
    exact h (le_antisymm hw (hz.2 (isInd.mpr hn) hw))
theorem tapInRange {C : Circuit} {i : Nat} {z : Board} (h : tap C i z=true) : i<26+C.size := by
  by_contra! he
  have le : (C.wires (List.ofFn (vec z))).length ≤ i := by
    change (PlaneOrdered.wf C.gates (List.ofFn (vec z))).length ≤ i
    rw [PlaneOrdered.wf_len,List.length_ofFn]
    exact he
  have bad := List.getD_eq_default (C.wires (List.ofFn (vec z))) false le
  unfold tap at h
  rw [bad] at h
  contradiction
end Plane
namespace Grant18948
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Plane
set_option maxHeartbeats 0
/-- The first literal premise of the checked R-18948-2 reduction. -/
theorem evaluates : have x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) =>
        (↑x1 + ↑x2) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)];
      have x2 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ)) → Prop := fun (x2 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))) =>
        Maximal (fun (x3 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))) => ∀ x4 ∈ x3.1, ∀ x6 ∈ x3.2, ¬x1 x4 x6) x2;
      have x3 : PEqualNP.CircuitLowerBounds.Circuit → Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → ℕ → Bool :=
        fun (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 x5 : Finset (Fin (13 : ℕ))) (x6 : ℕ) =>
          (x3.wires (List.ofFn fun (x7 : Fin (26 : ℕ)) =>
            if ↑x7 < (13 : ℕ) then Decidable.decide (Fin.ofNat (13 : ℕ) ↑x7 ∈ x4)
            else Decidable.decide (Fin.ofNat (13 : ℕ) ↑x7 ∈ x5))).getD x6 Bool.false;
      ∀ (x4 : PEqualNP.CircuitLowerBounds.Circuit) (x5 : ℕ),
        PEqualNP.MetaComplexity.Monotone2 x4 →
        (26 : ℕ) ≤ x5 →
        (∀ (x8 x9 : Fin (13 : ℕ)), x1 x8 x9 → x3 x4 {x8} {x9} x5 = Bool.true) →
        (∀ (x9 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))), x2 x9 → x3 x4 x9.1 x9.2 x5 = Bool.false) →
        x5 < (26 : ℕ) + x4.size ∧
        ∀ (f : Fin (26 : ℕ) → Bool),
          (x4.wires (List.ofFn f)).getD x5 Bool.false = Bool.true ↔
            ∃ (p l : Fin (13 : ℕ)), x1 p l ∧ f (Fin.castAdd (13 : ℕ) p) = Bool.true ∧ f (Fin.natAdd (13 : ℕ) l) = Bool.true := by
  intro inc independent' read C w hm hw pos neg
  have p : Plane.positives C w w := fun a b h=>⟨pos a b h,pos a b h⟩
  have n : Plane.negatives C w w := fun z hz=>Or.inl (neg z hz)
  have full := (Plane.pair_exact (i:=w) (j:=w) hm).mp ⟨p,n⟩
  refine ⟨Plane.tapInRange (C:=C) (i:=w) (z:=({0},{0})) (pos 0 0 (by decide)),?_⟩
  intro x
  let P := Promise17245.pts x
  let L := Promise17245.lns x
  have h:=full (P,L)
  change (((C.wires (List.ofFn (Promise17245.vec P L))).getD w false=true) ∧
          ((C.wires (List.ofFn (Promise17245.vec P L))).getD w false=true)) ↔ _ at h
  rw [show Promise17245.vec P L=x from Promise17245.rebuild x,and_self] at h
  simp only [Plane.hit,P,L,Promise17245.pts,Promise17245.lns,Finset.mem_filter,Finset.mem_univ,true_and] at h
  refine h.trans ⟨?_,?_⟩
  · rintro ⟨a,ha,b,hb,ab⟩
    exact ⟨a,b,ab,ha,hb⟩
  · rintro ⟨a,b,ab,ha,hb⟩
    exact ⟨a,ha,b,hb,ab⟩
end Grant18948
