import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1760_aux
namespace Core

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

def appendGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem length_fold (gs : List Gate) (w : List Bool) :
    (gs.foldl appendGate w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [List.foldl,ih,appendGate,Nat.add_comm,Nat.add_left_comm]

theorem get_fold (gs : List Gate) (w : List Bool) (i : Nat) (hi : i < w.length) :
    (gs.foldl appendGate w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by simp [appendGate]; omega)]
    exact List.getD_append _ _ _ _ hi

theorem gate_formula (C : Circuit) (w : List Bool) (j : Nat) (hj : j < C.gates.length)
    (r s : Nat) (hr : r < w.length+j) (hs : s < w.length+j)
    (hop : (gateAt C j).op = .or) (hin : (gateAt C j).inputs = [r,s]) :
    (C.wires w).getD (w.length+j) false =
      ((C.wires w).getD r false || (C.wires w).getD s false) := by
  have hgat : gateAt C j = C.gates[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, hj]
  let pre := (C.gates.take j).foldl appendGate w
  have plen : pre.length = w.length+j := by simp [pre,length_fold,Nat.min_eq_left (Nat.le_of_lt hj)]
  have hdrop : C.gates.drop j = C.gates[j] :: C.gates.drop (j+1) :=
    List.drop_eq_getElem_cons hj
  have split : C.wires w = (C.gates.drop (j+1)).foldl appendGate (appendGate pre (gateAt C j)) := by
    change C.gates.foldl appendGate w = _
    conv_lhs => rw [← List.take_append_drop j C.gates, List.foldl_append, hdrop,
      List.foldl_cons, ← hgat]
  have hlen : (appendGate pre (gateAt C j)).length = w.length+j+1 := by simp [appendGate,plen]
  rw [split,get_fold _ _ _ (by omega),get_fold _ _ r (by omega),get_fold _ _ s (by omega)]
  simp only [appendGate]
  rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append _ _ _ _ (by omega),
    List.getD_append _ _ _ _ (by omega)]
  simp [plen,hop,hin,GateOp.eval]

def lit {k : Nat} (z : Fin k → Bool) (j : Fin k) : Fin (2*k) :=
  ⟨2*j.val + if z j then 1 else 0, by have := j.isLt; split <;> omega⟩

theorem lit_eq {k : Nat} (z z' : Fin k → Bool) (i j : Fin k) (h : lit z i = lit z' j) :
    i = j ∧ z i = z' j := by
  have hval := congrArg Fin.val h
  change 2*i.val + (if z i then 1 else 0) = 2*j.val + (if z' j then 1 else 0) at hval
  cases hi : z i <;> cases hj : z' j <;> simp [hi,hj] at hval ⊢ <;>
    (first | exact Fin.ext (by omega) | omega)

def mask {k : Nat} (z : Fin k → Bool) (T : Finset (Fin k)) : Finset (Fin (2*k)) :=
  T.image (lit z)

theorem mem_mask {k : Nat} (z : Fin k → Bool) (T : Finset (Fin k)) (l : Fin (2*k)) :
    l ∈ mask z T ↔ ∃ j ∈ T, l.val = 2*j.val + (if z j then 1 else 0) := by
  simp only [mask, Finset.mem_image]
  exact exists_congr fun j => and_congr_right fun _ =>
    ⟨fun h => (congrArg Fin.val h).symm, fun h => Fin.ext h.symm⟩

def unit {m : Nat} (i : Fin m) := List.ofFn (fun j : Fin m => decide (j = i))

def label {m : Nat} (C : Circuit) (i : Fin m) (w : Nat) :=
  (C.wires (unit i)).getD w false

def supp {m : Nat} (C : Circuit) (w : Nat) : Finset (Fin m) :=
  Finset.univ.filter (fun i => label C i w = true)

theorem read_supp {m : Nat} (C : Circuit) (w : Nat) (T : Finset (Fin m))
    (h : supp C w = T) (l : Fin m) : label C l w = decide (l ∈ T) := by
  have hm := Finset.ext_iff.mp h l
  cases he : label C l w <;> simp [supp,he] at hm ⊢ <;> exact hm

theorem input_label {m : Nat} (C : Circuit) (i j : Fin m) : label C i j.val = decide (j = i) := by
  unfold label Circuit.wires
  change (C.gates.foldl appendGate (unit i)).getD j.val false = _
  rw [get_fold _ _ _ (by simpa [unit] using j.isLt)]
  simp [unit, List.getD_eq_getElem?_getD, j.isLt]

theorem or_label {m : Nat} (C : Circuit) (i : Fin m) (j r s : Nat)
    (hj : j < C.size) (hr : r < m+j) (hs : s < m+j)
    (hop : (gateAt C j).op = .or) (hin : (gateAt C j).inputs = [r,s]) :
    label C i (m+j) = (label C i r || label C i s) := by
  have hlen : (unit i).length = m := by simp [unit]
  have h := gate_formula C (unit i) j hj r s (by omega) (by omega) hop hin
  simpa only [hlen,label] using h

theorem mask_noncontained {k n : Nat} (code : Fin n → Fin k → Bool)
    (i z : Fin n) (T U : Finset (Fin k)) (h : ∃ j ∈ T, code i j ≠ code z j) :
    ¬ mask (code i) T ⊆ mask (code z) U := by
  obtain ⟨j,hj,hd⟩ := h
  intro hs
  obtain ⟨l,hl,he⟩ := Finset.mem_image.mp (hs (Finset.mem_image_of_mem _ hj))
  obtain ⟨rfl,h⟩ := lit_eq _ _ _ _ he
  exact hd h.symm

theorem same_mask {k : Nat} (z : Fin k → Bool) (T U : Finset (Fin k)) :
    mask z T ⊆ mask z U → T ⊆ U := by
  intro h i hi
  obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hi))
  exact (lit_eq _ _ _ _ hji).1 ▸ hj

def flip {k : Nat} (x : Fin k → Bool) (a j : Fin k) : Bool :=
  if j = a then !x j else x j

end Core
end PEqualNP.Outside.L_lib_1760_aux


namespace PEqualNP.Outside.L_lib_1760_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open Core

abbrev Word (k : Nat) := Fin k→Bool
abbrev Mask (k : Nat) := Finset (Fin k)

def Dist {k n : Nat} (code : Fin n→Word k) (i j : Fin n) (A B : Mask k) : Prop :=
  ∃ h∈A, h∈B ∧ code i h ≠ code j h

theorem Dist.swap {k n : Nat} {code : Fin n→Word k} {i j : Fin n} {A B : Mask k}
    (h : Dist code i j A B) : Dist code j i B A := by
  obtain ⟨l,hl,hr,hNe⟩ := h
  exact ⟨l,hr,hl,hNe.symm⟩

theorem Dist.grow {k n : Nat} {code : Fin n→Word k} {i j : Fin n} {A B S T : Mask k}
    (h : Dist code i j A B) (hS : A⊆S) (hT : B⊆T) : Dist code i j S T := by
  obtain ⟨w,hA,hB,he⟩ := h
  exact ⟨w,hS hA,hT hB,he⟩

def Fits {k n : Nat} (code : Fin n→Word k) (keep : Bool→Fin n→Mask k) : Prop :=
  ∀ i j, i≠j → Dist code i j (keep false i) (keep true j)

theorem cross {k n : Nat} {code : Fin n→Word k} {keep : Bool→Fin n→Mask k} (hFit : Fits code keep)
    (b : Bool) (i j : Fin n) (hne : i≠j) : Dist code i j (keep b i) (keep (!b) j) := by
  cases b
  · exact hFit i j hne
  · exact (hFit j i hne.symm).swap

theorem separate {k n : Nat} {code : Fin n→Word k} {keep : Bool→Fin n→Mask k} (hFit : Fits code keep)
    (b : Bool) (i j : Fin n) (hne : i≠j) : ∃ a∈keep b i, code i a ≠ code j a := by
  obtain ⟨a,ha,_,he⟩ := cross hFit b i j hne
  exact ⟨a,ha,he⟩

theorem dense_masks {k n : Nat} (code : Fin n→Word k) (hinj : Function.Injective code)
    (hn : 2^k+2<2*n) (i : Fin n) (T : Mask k)
    (h : ∀ j, i≠j → ∃ a∈T, code i a ≠ code j a) : 2≤T.card := by
  classical
  by_contra! hl
  by_cases he : T.card=0
  · have hneq : ∃ j : Fin n, i≠j := by
      have hc : 1 < n := by
        have : 0 < 2^k := by positivity
        omega
      by_cases h₀ : i.val=0
      · exact ⟨⟨1,hc⟩,fun e => by
          have he : i.val=1 := congrArg Fin.val e
          omega⟩
      · exact ⟨⟨0,by omega⟩,fun e => h₀ (congrArg Fin.val e)⟩
    obtain ⟨j,hj⟩ := hneq
    obtain ⟨a,ha,_⟩ := h j hj
    simp [Finset.card_eq_zero.mp he] at ha
  have hc : T.card=1 := by omega
  obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hc
  let X := ↥((Finset.univ : Finset (Fin n)).erase i)
  let e (x : X×Bool) : Word k := fun j => if j=a then x.2 else code x.1.val j
  have hGet (j : X) : code j.val a = !(code i a) := by
    obtain ⟨u,hu,hd⟩ := h j.val ((Finset.mem_erase.mp j.property).1.symm)
    rw [Finset.mem_singleton.mp hu] at hd
    cases h₁ : code i a <;> cases h₂ : code j.val a <;> simp_all 
  have hInj : Function.Injective e := by
    intro x y hxy
    apply Prod.ext
    · apply Subtype.ext
      apply hinj
      funext j
      by_cases hj : j=a
      · subst j; rw [hGet,hGet]
      · simpa [e,hj] using congrFun hxy j
    · simpa [e] using congrFun hxy a
  have e := Fintype.card_le_of_injective e hInj
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin] at e
  have e' : Fintype.card X=n-1 := by
    change Fintype.card ↥((Finset.univ : Finset (Fin n)).erase i)=n-1
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  rw [e'] at e
  omega

def Critical {k n : Nat} (keep : Bool→Fin n→Mask k) (i : Fin n) : Prop :=
  2≤(keep false i\keep true i).card ∧ 2≤(keep true i\keep false i).card

noncomputable def criticalIndices {k n : Nat} (keep : Bool→Fin n→Mask k) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (Critical keep)

def Common {k n : Nat} (keep : Bool→Fin n→Mask k) (side : Fin n→Bool) (add : Fin n→Option (Fin k)) (i : Fin n) :
    Mask k := match add i with
      | none => keep (side i) i
      | some a => insert a (keep (side i) i)

theorem common_ge {k n : Nat} (keep : Bool→Fin n→Mask k) (side : Fin n→Bool)
    (add : Fin n→Option (Fin k)) (i : Fin n) : keep (side i) i ⊆ Common keep side add i := by
  unfold Common
  cases add i
  · exact fun _ => id
  · exact Finset.subset_insert _ _

theorem lite_plan {k n : Nat} (keep : Bool→Fin n→Mask k) (i : Fin n) (hi : ¬Critical keep i) :
    ∃ (b : Bool) (p : Option (Fin k)),
      (∀ a, p=some a → ¬keep (!b) i ⊆ keep b i) ∧
      ∀ c : Bool, keep c i⊆(match p with | none => keep b i | some a => insert a (keep b i)) := by
  classical
  have h : ∃ b : Bool, (keep (!b) i\keep b i).card≤1 := by
    by_contra! hn
    exact hi ⟨hn true,hn false⟩
  obtain ⟨b,hb⟩ := h
  by_cases hc : (keep (!b) i\keep b i).card=0
  · have hs : keep (!b) i⊆keep b i :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc)
    refine ⟨b,none,by simp,fun c => ?_⟩
    cases c <;> cases b <;> simp_all
  · have hc' : (keep (!b) i\keep b i).card=1 := by omega
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc'
    refine ⟨b,some a,fun _ _ hn => ?_,fun c => ?_⟩
    · have hA : a∈keep (!b) i\keep b i := by rw [ha]; simp
      exact (Finset.mem_sdiff.mp hA).2 (hn (Finset.mem_sdiff.mp hA).1)
    · by_cases hs : c=b
      · subst c
        exact Finset.subset_insert _ _
      · have hC : c= !b := by cases b <;> cases c <;> simp_all
        subst c
        intro x hx
        by_cases H : x∈keep b i
        · exact Finset.mem_insert_of_mem H
        · have hX : x∈keep (!b) i\keep b i := Finset.mem_sdiff.mpr ⟨hx,H⟩
          rw [ha] at hX
          exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hX))

theorem choose_plan {k n : Nat} (code : Fin n→Word k) (keep : Bool→Fin n→Mask k) (hFit : Fits code keep)
    (hn : (criticalIndices keep).card≤4) :
    ∃ (side : Fin n→Bool) (p : Fin n→Option (Fin k)),
      (∀ i a, p i=some a → ¬keep (!(side i)) i⊆keep (side i) i) ∧
      Fits code (fun _ => Common keep side p) := by
  classical
  let S := Finset.univ.filter (Critical keep)
  let idx : ↥S ≃ Fin S.card := S.equivFin
  have sI (i : Fin n) (h : Critical keep i) : i∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  let grp (i : Fin n) (hi : Critical keep i) := decide (2≤(idx ⟨i,sI i hi⟩).val)
  have inject_val (i j : Fin n) (hi : Critical keep i) (hj : Critical keep j)
      (he : (idx ⟨i,sI i hi⟩).val=(idx ⟨j,sI j hj⟩).val) : i=j :=
    congrArg Subtype.val (idx.injective (Fin.ext he))
  have room (i j q : Fin n) (hi : Critical keep i) (hj : Critical keep j) (hq : Critical keep q)
      (hij : grp j hj=grp i hi) (hiq : grp q hq=grp i hi)
      (hJ : j≠i) (hQ : q≠i) : j=q := by
    have e1 := (idx ⟨i,sI i hi⟩).isLt
    have e2 := (idx ⟨j,sI j hj⟩).isLt
    have e3 := (idx ⟨q,sI q hq⟩).isLt
    change S.card≤4 at hn
    apply inject_val j q hj hq
    have A : (idx ⟨j,sI j hj⟩).val ≠ (idx ⟨i,sI i hi⟩).val := fun h => hJ (inject_val j i hj hi h)
    have B : (idx ⟨q,sI q hq⟩).val ≠ (idx ⟨i,sI i hi⟩).val := fun h => hQ (inject_val q i hq hi h)
    have H₁ := Bool.eq_iff_iff.mp hij
    have H₂ := Bool.eq_iff_iff.mp hiq
    simp only [grp,decide_eq_true_eq] at H₁ H₂
    by_cases h : 2≤(idx ⟨i,sI i hi⟩).val
    · have hj' := H₁.mpr h; have hq' := H₂.mpr h; omega
    · have hj' := fun h' => h (H₁.mp h'); have hq' := fun h' => h (H₂.mp h'); omega
  let Peer (i : Fin n) (h : Critical keep i) :=
    ∃ j, ∃ he : Critical keep j, j≠i ∧ grp j he=grp i h
  have strategy (i : Fin n) :
      ∃ (b : Bool) (p : Option (Fin k)),
        (∀ a, p=some a → ¬keep (!b) i⊆keep b i) ∧
        (∀ hi : Critical keep i, b=grp i hi ∧ ∀ j (hj : Critical keep j), i≠j → grp j hj=grp i hi →
          Dist code i j (match p with | none => keep b i | some a => insert a (keep b i)) (keep b j)) ∧
        (¬Critical keep i → ∀ t : Bool, keep t i⊆(match p with | none => keep b i | some a => insert a (keep b i))) := by
    by_cases hi : Critical keep i
    · let b := grp i hi
      by_cases hx : Peer i hi
      · obtain ⟨j,hj,hnj,hEq⟩ := hx
        obtain ⟨a,hA,hB,hNe⟩ := cross hFit (!b) i j hnj.symm
        have hLarge : 2 ≤ (keep (!b) i\keep b i).card := by
          cases b
          · exact hi.2
          · exact hi.1
        have hC : ¬ keep (!b) i ⊆ keep b i := by
          intro hSub
          rw [Finset.sdiff_eq_empty_iff_subset.mpr hSub,Finset.card_empty] at hLarge
          omega
        refine ⟨b,some a,fun _ _ => hC,fun _ => ⟨rfl,fun q hq hn' he' => ?_⟩,fun h => (h hi).elim⟩
        have h := room i q j hi hq hj he' hEq hn'.symm hnj
        subst q
        exact ⟨a,Finset.mem_insert_self _ _,by simpa using hB,hNe⟩
      · exact ⟨b,none,by simp,fun _ => ⟨rfl,fun j hj h he => (hx ⟨j,hj,h.symm,he⟩).elim⟩,
          fun h => (h hi).elim⟩
    · obtain ⟨b,p,hN,hKeep⟩ := lite_plan keep i hi
      exact ⟨b,p,hN,fun h => (hi h).elim,fun _ => hKeep⟩
  choose b p hp hGrp hFull using strategy
  refine ⟨b,p,hp,fun i j hne => ?_⟩
  have keepI := common_ge keep b p i
  have keepJ := common_ge keep b p j
  by_cases hi : Critical keep i
  · by_cases hj : Critical keep j
    · by_cases H : b j=b i
      · have he : grp j hj=grp i hi := ((hGrp j hj).1.symm.trans H).trans (hGrp i hi).1
        have hD := (hGrp i hi).2 j hj hne he
        exact hD.grow (fun _ => id) (H.symm ▸ keepJ)
      · have hJ : b j= !(b i) := by cases h₁ : b i <;> cases h₂ : b j <;> simp_all
        exact (cross hFit (b i) i j hne).grow keepI (hJ ▸ keepJ)
    · exact (cross hFit (b i) i j hne).grow keepI (hFull j hj _)
  · exact ((cross hFit (b j) j i hne.symm).swap).grow (hFull i hi _) keepJ

def IsOR (g : Gate) : Prop := g.op=.or ∧ g.inputs.length=2

def Good (m : Nat) (G : List Gate) : Prop :=
  ReadsBack m ⟨G,0⟩ ∧ ∀ g∈G, IsOR g

def val (G : List Gate) (w : List Bool) : List Bool := G.foldl appendGate w

def Has {m : Nat} (G : List Gate) (f : Fin m→Bool) : Prop :=
  ∃ j < m+G.length, ∀ l : Fin m, (val G (unit l)).getD j false=f l

theorem good_nil (m : Nat) : Good m [] := by simp [Good,ReadsBack]

theorem good_push {m : Nat} {G : List Gate} (hG : Good m G) (a b : Nat)
    (ha : a < m+G.length) (hb : b < m+G.length) : Good m (G++[⟨.or,[a,b]⟩]) := by
  let g : Gate := ⟨.or,[a,b]⟩
  constructor
  · intro j hj i hi
    change i ∈ ((G++[g]).getD j ⟨.or,[]⟩).inputs at hi
    by_cases h : j < G.length
    · rw [List.getD_append _ _ _ _ h] at hi
      exact hG.1 j h i hi
    · change j < (G++[g]).length at hj
      have he : j=G.length := by simp only [List.length_append,List.length_singleton] at hj; omega
      subst j
      simp [g] at hi
      rcases hi with rfl|rfl <;> assumption
  · intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · exact hG.2 t ht
    · obtain rfl := List.mem_singleton.mp ht
      simp [IsOR]

theorem raw {m : Nat} (G : List Gate) (i : Fin m) : Has G (fun l => decide (i=l)) := by
  refine ⟨i.val,by have := i.isLt; omega,fun l => ?_⟩
  exact input_label ⟨G,0⟩ l i

theorem keep_old {m : Nat} {G H : List Gate} {f : Fin m→Bool} (h : G<+:H) (hf : Has G f) :
    Has H f := by
  obtain ⟨R,rfl⟩ := h
  obtain ⟨i,hi,hs⟩ := hf
  refine ⟨i,by simp only [List.length_append]; omega,fun l => ?_⟩
  unfold val at hs ⊢
  rw [List.foldl_append,get_fold _ _ _ (by rw [length_fold]; simpa [unit] using hi),hs]

theorem has_congr {m : Nat} {G : List Gate} {f g : Fin m→Bool} (h : Has G f) (he : ∀ l, f l=g l) :
    Has G g := (funext he) ▸ h

theorem add_or {m : Nat} {G : List Gate} {f g : Fin m→Bool} (h : Good m G)
    (hf : Has G f) (hg : Has G g) :
    ∃ H, Good m H ∧ G<+:H ∧ H.length=G.length+1 ∧ Has H (fun l => f l||g l) := by
  obtain ⟨a,ha,hfv⟩ := hf
  obtain ⟨b,hb,hgv⟩ := hg
  let J : Circuit := ⟨G++[⟨.or,[a,b]⟩],0⟩
  have he : gateAt J G.length = ⟨.or,[a,b]⟩ := by simp [gateAt,J]
  refine ⟨J.gates,good_push h a b ha hb,⟨_,rfl⟩,by simp [J],m+G.length,by simp [J],fun l => ?_⟩
  change label J l (m+G.length)=_
  rw [or_label J l _ _ _ (by simp [J,Circuit.size]) ha hb (by rw [he]) (by rw [he])]
  unfold label Circuit.wires
  change (((G++[_]).foldl appendGate (unit l)).getD a false ||
    ((G++[_]).foldl appendGate (unit l)).getD b false) = _
  unfold val at hfv hgv
  simp only [List.foldl_append]
  rw [get_fold [⟨.or,[a,b]⟩] (G.foldl appendGate (unit l)) a (by rw [length_fold]; simpa [unit] using ha),
    get_fold [⟨.or,[a,b]⟩] (G.foldl appendGate (unit l)) b (by rw [length_fold]; simpa [unit] using hb),hfv,hgv]

theorem gate_parts (C : Circuit) (m : Nat) (hB : ReadsBack m C)
    (hG : ∀ g∈C.gates, IsOR g) (i : Nat) (hi : i < C.size) :
    ∃ a b : Nat, a < m+i ∧ b < m+i ∧ (gateAt C i).op=.or ∧ (gateAt C i).inputs=[a,b] := by
  have hg : gateAt C i∈C.gates := by
    rw [gateAt,List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  obtain ⟨ho,hLen⟩ := hG _ hg
  obtain ⟨a,b,h⟩ := List.length_eq_two.mp hLen
  exact ⟨a,b,hB i hi a (by simp [h]),hB i hi b (by simp [h]),ho,h⟩

def Active (m : Nat) (C : Circuit) (D : Finset Nat) (i : Nat) : Prop :=
  ∀ j∈D, ¬supp (m := m) C j ⊆ supp C i

noncomputable def activeIndices (m : Nat) (C : Circuit) (D : Finset Nat) (n : Nat) : Finset Nat := by
  classical
  exact (Finset.range n).filter (fun j => Active m C D (m+j))

theorem active_down {m : Nat} {C : Circuit} {D : Finset Nat} {i j : Nat}
    (hi : Active m C D i) (h : supp (m := m) C j ⊆ supp C i) : Active m C D j :=
  fun t ht hh => hi t ht (hh.trans h)

theorem retained_net (m : Nat) (C : Circuit) (hBack : ReadsBack m C)
    (hOR : ∀ g∈C.gates, IsOR g) (D : Finset Nat) :
    ∃ G, Good m G ∧ G.length=(activeIndices m C D C.size).card ∧
      ∀ w < m+C.size, Active m C D w → Has G (fun l : Fin m => label C l w) := by
  classical
  let act (j : Nat) := Active m C D (m+j)
  have build (n : Nat) (hn : n≤C.size) :
       ∃ G, Good m G ∧ G.length=((Finset.range n).filter act).card ∧
         ∀ w < m+n, Active m C D w → Has G (fun l : Fin m => label C l w) := by
    induction n with
    | zero =>
      refine ⟨[],good_nil _,by simp,fun w hw _ => ?_⟩
      let i : Fin m := ⟨w,by simpa using hw⟩
      exact has_congr (raw [] i) (fun l => (input_label C l i).symm)
    | succ n ih =>
      obtain ⟨G,hG,hLen,hAvail⟩ := ih (by omega)
      have hcount : ((Finset.range (n+1)).filter act).card =
          ((Finset.range n).filter act).card + (if act n then 1 else 0) := by
        rw [Finset.range_add_one,Finset.filter_insert]
        split <;> simp_all [Finset.card_insert_of_notMem]
      by_cases hA : act n
      · obtain ⟨a,b,ha,hb,hOp,hIn⟩ := gate_parts C m hBack hOR n (by omega)
        have hg (l : Fin m) := or_label C l n a b (by omega) ha hb hOp hIn
        have he : supp (m := m) C a⊆supp C (m+n) ∧ supp (m := m) C b⊆supp C (m+n) := by
          constructor <;> intro z hz <;>
            simp only [supp,Finset.mem_filter,Finset.mem_univ,true_and,hg] at hz ⊢ <;> simp [hz]
        obtain ⟨H,hH,hPre,hL,hv⟩ := add_or hG (hAvail a ha (active_down hA he.1))
          (hAvail b hb (active_down hA he.2))
        refine ⟨H,hH,by rw [hL,hLen,hcount,if_pos hA],fun w hw hAct => ?_⟩
        by_cases hh : w=m+n
        · subst w
          exact has_congr hv (fun l => (hg l).symm)
        · exact keep_old hPre (hAvail w (by omega) hAct)
      · refine ⟨G,hG,by rwa [hcount,if_neg hA,Nat.add_zero],fun w hw hAct => ?_⟩
        have hNe : w≠m+n := fun he => hA (show Active m C D (m+n) from he ▸ hAct)
        exact hAvail w (by omega) hAct
  exact build C.size le_rfl

def Decoder (k d : Nat) (target : Finset (Finset (Fin (2*k)))) : Prop :=
  ∃ C : Circuit, C.size≤d ∧ ReadsBack (2*k) C ∧ (∀ g∈C.gates, IsOR g) ∧
    ∀ T∈target, ∃ w<2*k+C.size, ∀ l : Fin (2*k), label C l w=decide (l∈T)

def bank {k n : Nat} (code : Fin n→Word k) (keep : Bool→Fin n→Mask k) : Finset (Finset (Fin (2*k))) :=
  Finset.univ.image (fun e : Bool×Fin n => mask (code e.2) (keep e.1 e.2))

theorem pad_count {k n : Nat} (code : Fin n→Word k) (keep : Bool→Fin n→Mask k) (side : Fin n→Bool)
    (p : Fin n→Option (Fin k)) (G : List Gate) (hG : Good (2*k) G)
    (hB : ∀ i, Has G (fun l : Fin (2*k) => decide (l∈mask (code i) (keep (side i) i))))
    (A : Finset (Fin n)) :
    ∃ H, Good (2*k) H ∧ G<+:H ∧ H.length≤G.length+(A.filter (fun i => (p i).isSome)).card ∧
      ∀ i∈A, Has H (fun l : Fin (2*k) => decide (l∈mask (code i) (Common keep side p i))) := by
  classical
  induction A using Finset.induction_on generalizing G with
  | empty => exact ⟨G,hG,List.prefix_rfl,by simp,by simp⟩
  | insert i A hi ih =>
    obtain ⟨H,hH,hPre,hLen,hDone⟩ := ih G hG hB
    cases hp : p i with
    | none =>
      refine ⟨H,hH,hPre,by simpa [Finset.filter_insert,hp] using hLen,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact has_congr (keep_old hPre (hB j)) (fun l => by simp [Common,hp])
      · exact hDone _ hj
    | some a =>
      obtain ⟨J,hJ,hF,hSize,hOut⟩ := add_or hH (keep_old hPre (hB i)) (raw H (lit (code i) a))
      refine ⟨J,hJ,hPre.trans hF,?_,fun j hj => ?_⟩
      · rw [Finset.filter_insert,if_pos (by simp [hp]),Finset.card_insert_of_notMem (by simp [hi]),hSize]
        omega
      · rcases Finset.mem_insert.mp hj with rfl|hj
        · apply has_congr hOut
          intro l
          apply Bool.eq_iff_iff.mpr
          simp only [Common,hp,Bool.or_eq_true,decide_eq_true_eq,mask,Finset.image_insert,Finset.mem_insert]
          exact or_comm.trans (or_congr eq_comm ⟨of_decide_eq_true,decide_eq_true⟩)
        · exact keep_old hF (hDone _ hj)

theorem implement_plan {k n d : Nat} (code : Fin n→Word k) (hinj : Function.Injective code)
    (hN : 2^k+2<2*n) (keep : Bool→Fin n→Mask k) (hFit : Fits code keep)
    (hDec : Decoder k d (bank code keep)) (side : Fin n→Bool) (p : Fin n→Option (Fin k))
    (hPad : ∀ i a, p i=some a → ¬keep (!(side i)) i⊆keep (side i) i) :
    Decoder k d (bank code (fun _ => Common keep side p)) := by
  classical
  obtain ⟨C,hl,hBack,hOR,hOut⟩ := hDec
  have hT (b : Bool) (i : Fin n) :
      ∃ w<2*k+C.size, supp (m := 2*k) C w=mask (code i) (keep b i) := by
    have H : mask (code i) (keep b i)∈bank code keep :=
      Finset.mem_image.mpr ⟨(b,i),Finset.mem_univ _,rfl⟩
    obtain ⟨j,hj,h⟩ := hOut _ H
    refine ⟨j,hj,?_⟩
    ext l
    simp [supp,h]
  choose tap hvalid ht using hT
  have cards (b : Bool) (i : Fin n) : 2≤(supp (m := 2*k) C (tap b i)).card := by
    rw [ht]
    have hi : Function.Injective (lit (code i)) := fun a b h => (lit_eq _ _ _ _ h).1
    rw [mask,Finset.card_image_of_injective _ hi]
    exact dense_masks code hinj hN i _ (separate hFit b i)
  have gate (b : Bool) (i : Fin n) : 2*k≤tap b i := by
    by_contra! he
    let u : Fin (2*k) := ⟨tap b i,he⟩
    have hSupp : supp (m := 2*k) C (tap b i)={u} := by
      ext l
      change l∈supp C u.val ↔ _
      simp [supp,input_label,eq_comm]
    have h := cards b i
    simp [hSupp] at h
  let P := Finset.univ.filter (fun i => (p i).isSome)
  let D := P.image (fun i => tap (!(side i)) i)
  have dead (i : Fin n) : Active (2*k) C D (tap (side i) i) := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
    rw [ht,ht]
    by_cases he : a=i
    · subst a
      cases e : p i with
      | none => simp [P,e] at ha
      | some s => exact fun h => hPad i s e (same_mask _ _ _ h)
    · exact mask_noncontained code a i _ _ (separate hFit _ _ _ he)
  obtain ⟨G,hG,hL,hHave⟩ := retained_net (2*k) C hBack hOR D
  have hB (i : Fin n) : Has G (fun l : Fin (2*k) => decide (l∈mask (code i) (keep (side i) i))) :=
    has_congr (hHave _ (hvalid _ _) (dead i)) (read_supp C _ _ (ht _ _))
  have hDead : P.card+G.length≤C.size := by
    let A := activeIndices (2*k) C D C.size
    let B := (Finset.range C.size)\A
    have hrange : A⊆Finset.range C.size := Finset.filter_subset _ _
    have hTotal : A.card+B.card=C.size := by
      have h := Finset.card_sdiff_of_subset hrange
      rw [Finset.card_range] at h
      have H := Finset.card_le_card hrange
      change B.card=C.size-A.card at h
      rw [Finset.card_range] at H
      omega
    let f (i : Fin n) := tap (!(side i)) i-2*k
    have hF : ∀ i∈P, f i∈B := by
      intro i hi
      have he : 2*k+f i=tap (!(side i)) i := by dsimp [f]; have := gate (!(side i)) i; omega
      have hi' := hvalid (!(side i)) i
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),fun h => ?_⟩
      have H : Active (2*k) C D (2*k+f i) := (Finset.mem_filter.mp h).2
      have hD : tap (!(side i)) i∈D := Finset.mem_image_of_mem _ hi
      rw [he] at H
      exact H _ hD (Finset.Subset.refl _)
    have hiF : Set.InjOn f (↑P : Set (Fin n)) := by
      intro i hi j hj he
      by_contra hm
      have he' : tap (!(side i)) i=tap (!(side j)) j := by
        dsimp [f] at he
        have := gate (!(side i)) i; have := gate (!(side j)) j; omega
      have hEq := congrArg (supp (m := 2*k) C) he'
      rw [ht,ht] at hEq
      exact mask_noncontained code i j _ _ (separate hFit _ _ _ hm) (by rw [hEq])
    have h := Finset.card_le_card_of_injOn f hF hiF
    change G.length=A.card at hL
    omega
  obtain ⟨H,hH,_,hSize,hDone⟩ := pad_count code keep side p G hG hB Finset.univ
  refine ⟨⟨H,0⟩,?_,hH.1,hH.2,fun T hT => ?_⟩
  · change H.length≤d
    change H.length≤G.length+P.card at hSize
    omega
  · obtain ⟨⟨b,i⟩,_,rfl⟩ := Finset.mem_image.mp hT
    exact hDone i (Finset.mem_univ _)

def Hull {k : Nat} (word : Word k) (M : Mask k) (z : Word k) : Prop :=
  ∀ a∈M, z a=word a

noncomputable def holes {k n : Nat} (code : Fin n→Word k) : Finset (Word k) := by
  classical
  exact Finset.univ.filter (fun z => ∀ i, code i≠z)

noncomputable def witness_holes {k n : Nat} (code : Fin n→Word k) (keep : Bool→Fin n→Mask k)
    (b : Bool) : Finset (Word k) := by
  classical
  exact Finset.univ.filter (fun z => ∃ i, Critical keep i ∧
    Hull (code i) (keep b i) z ∧ ¬Hull (code i) (keep (!b) i) z)

theorem hull_cross {k n : Nat} {code : Fin n→Word k} {keep : Bool→Fin n→Mask k} (hFit : Fits code keep)
    (b : Bool) (i j : Fin n) (hne : i≠j) (z : Word k)
    (hi : Hull (code i) (keep b i) z) (hj : Hull (code j) (keep (!b) j) z) : False := by
  obtain ⟨a,hA,hB,he⟩ := cross hFit b i j hne
  exact he ((hi _ hA).symm.trans (hj _ hB))

theorem witness_disjoint {k n : Nat} {code : Fin n→Word k} {keep : Bool→Fin n→Mask k} (hFit : Fits code keep) :
    Disjoint (witness_holes code keep false) (witness_holes code keep true) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hx hy
  obtain ⟨i,_,hI,hIn⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨j,_,hJ,hJn⟩ := (Finset.mem_filter.mp hy).2
  by_cases he : i=j
  · subst j; exact hIn hJ
  · exact hull_cross hFit false i j he z hI hJ

theorem witness_in {k n : Nat} {code : Fin n→Word k} {keep : Bool→Fin n→Mask k} (hFit : Fits code keep)
    (b : Bool) : witness_holes code keep b⊆holes code := by
  classical
  intro x hx
  obtain ⟨i,_,hi,hno⟩ := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j he => ?_⟩
  subst x
  by_cases e : i=j
  · subst j
    exact hno (fun _ _ => rfl)
  · obtain ⟨a,hM,hNe⟩ := separate hFit b i j e
    exact hNe (hi _ hM).symm

theorem square_mem {k n : Nat} (code : Fin n→Word k) (keep : Bool→Fin n→Mask k)
    (i : Fin n) (hi : Critical keep i) (b : Bool) (a c : Fin k)
    (ha : a∈keep (!b) i\keep b i) (hc : c∈keep (!b) i\keep b i) (he : a≠c) :
    flip (code i) a∈witness_holes code keep b ∧ flip (code i) c∈witness_holes code keep b ∧
      flip (flip (code i) a) c∈witness_holes code keep b := by
  classical
  obtain ⟨ha',ha⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hc',hc⟩ := Finset.mem_sdiff.mp hc
  have fl (d : Fin k) (hd : d∈keep (!b) i) (hd' : d∉keep b i) :
      flip (code i) d∈witness_holes code keep b := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,i,hi,fun j hj => ?_,fun hn => ?_⟩
    · have he : j≠d := fun eq => hd' (eq ▸ hj)
      simp [Core.flip,he]
    · have e := hn d hd
      cases ht : code i d <;> simp [Core.flip,ht] at e
  refine ⟨fl a ha' ha,fl c hc' hc,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,?_,?_⟩⟩
  · intro d hd
    have h1 : d≠a := fun eq => ha (eq ▸ hd)
    have h2 : d≠c := fun eq => hc (eq ▸ hd)
    simp [Core.flip,h1,h2]
  · intro hE
    have h := hE c hc'
    cases ht : code i c <;> simp [Core.flip,he.symm,ht] at h

def three {k : Nat} (x : Word k) (a c : Fin k) : Finset (Word k) :=
    {flip x a,flip x c,flip (flip x a) c}

theorem bool_switch (b : Bool) : (!b) ≠ b := by cases b <;> decide

theorem three_distinct {k : Nat} (x : Word k) (a c : Fin k) (h : a≠c) :
    flip x a≠flip x c ∧ flip x a≠flip (flip x a) c ∧ flip x c≠flip (flip x a) c := by
  refine ⟨?_,?_,?_⟩
  · intro e
    have g := congrFun e a
    exact bool_switch (x a) (by simpa [Core.flip,h] using g)
  · intro e
    have g := congrFun e c
    have g' : Core.flip x a c = !(Core.flip x a c) := by
      simpa only [Core.flip,ite_true] using g
    exact bool_switch _ g'.symm
  · intro e
    have g := congrFun e a
    exact bool_switch (x a) (by simpa [Core.flip,h] using g.symm)

theorem three_card {k : Nat} (x : Word k) (a c : Fin k) (h : a≠c) : (three x a c).card=3 := by
  obtain ⟨h1,h2,h3⟩ := three_distinct x a c h
  simp [three,Finset.card_insert_of_notMem,h1,h2,h3]

theorem recover_center {k : Nat} (x : Word k) (a c i : Fin k) (h : a≠c) :
    (∑ z∈three x a c,(z i).toNat)%2=(x i).toNat := by
  obtain ⟨h₁,h₂,h₃⟩ := three_distinct x a c h
  unfold three
  rw [Finset.sum_insert (by simp [h₁,h₂]),Finset.sum_insert (by simp [h₃]),Finset.sum_singleton]
  by_cases ha : i=a <;> by_cases hc : i=c
  · exact (h (ha.symm.trans hc)).elim
  · subst i; cases hx : x a <;> simp [Core.flip,h,hx,Bool.toNat]
  · subst i; cases hx : x c <;> simp [Core.flip,h.symm,hx,Bool.toNat]
  · cases hx : x i <;> simp [Core.flip,ha,hc,hx,Bool.toNat]

theorem many_squares {k n : Nat} (code : Fin n→Word k) (hInj : Function.Injective code)
    (keep : Bool→Fin n→Mask k) (I : Finset (Fin n)) (hI : ∀ i∈I, Critical keep i)
    (hC : 5≤I.card) (b : Bool) :
    5≤(witness_holes code keep b).card ∧
      ∀ i∈I, ∃ a c : Fin k, a≠c ∧
        flip (code i) a∈witness_holes code keep b ∧ flip (code i) c∈witness_holes code keep b ∧
          flip (flip (code i) a) c∈witness_holes code keep b := by
  classical
  let H := witness_holes code keep b
  have one (i : Fin n) (hi : i∈I) :
      ∃ a c : Fin k, a≠c ∧ flip (code i) a∈H ∧ flip (code i) c∈H ∧ flip (flip (code i) a) c∈H := by
    have h : 1<(keep (!b) i\keep b i).card := by
      cases b
      · exact (hI i hi).2
      · exact (hI i hi).1
    obtain ⟨a,ha,c,hc,he⟩ := Finset.one_lt_card_iff_nontrivial.mp h
    exact ⟨a,c,he,square_mem code keep i (hI i hi) b a c ha hc he⟩
  refine ⟨?_,one⟩
  have each (i : ↥I) := one i.val i.property
  choose a c he hA hC' hAC using each
  let f (i : ↥I) := three (code i.val) (a i) (c i)
  have hBound (i : ↥I) : f i∈H.powersetCard 3 := by
    refine Finset.mem_powersetCard.mpr ⟨?_,three_card _ _ _ (he i)⟩
    intro x hx
    have h : x=flip (code i.val) (a i) ∨ x=flip (code i.val) (c i) ∨
        x=flip (flip (code i.val) (a i)) (c i) := by simpa [f,three] using hx
    rcases h with rfl|rfl|rfl
    · exact hA i
    · exact hC' i
    · exact hAC i
  have hInjF : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply hInj
    funext l
    have he' := congrArg (fun S : Finset (Word k) => (∑ z∈S,(z l).toNat)%2) h
    simp only [f,recover_center _ _ _ _ (he i),recover_center _ _ _ _ (he j)] at he'
    cases h₁ : code i.val l <;> cases h₂ : code j.val l <;> simp_all
  let F (i : ↥I) : ↥(H.powersetCard 3) := ⟨f i,hBound i⟩
  have hC' := Fintype.card_le_of_injective F (fun _ _ e => hInjF (congrArg Subtype.val e))
  rw [Fintype.card_coe,Fintype.card_coe,Finset.card_powersetCard] at hC'
  by_contra! hn
  change H.card < 5 at hn
  have he := Nat.choose_le_choose 3 (show H.card≤4 by omega)
  have h0 : Nat.choose 4 3=4 := by decide
  omega

theorem main {k n d : Nat} (code : Fin n→Word k) (hinj : Function.Injective code) (hN : 2^k+2<2*n)
    (h : ∃ keep, Fits code keep ∧ Decoder k d (bank code keep))
    (hc : ¬∃ m : Fin n→Mask k, Fits code (fun _ => m) ∧ Decoder k d (bank code (fun _ => m))) :
    10≤(holes code).card ∧ ∃ (H : Bool→Finset (Word k)) (I : Finset (Fin n)),
      Disjoint (H false) (H true) ∧ (∀ b, H b⊆holes code) ∧ 5≤I.card ∧
      ∀ i∈I, ∀ b : Bool, ∃ a c : Fin k, a≠c ∧
        flip (code i) a∈H b ∧ flip (code i) c∈H b ∧ flip (flip (code i) a) c∈H b := by
  classical
  obtain ⟨keep,hF,hD⟩ := h
  let I := criticalIndices keep
  have hI : 5≤I.card := by
    by_contra! h
    change (criticalIndices keep).card < 5 at h
    obtain ⟨s,p,hP,hK⟩ := choose_plan code keep hF (by omega)
    exact hc ⟨Common keep s p,hK,implement_plan code hinj hN keep hF hD s p hP⟩
  let H := witness_holes code keep
  have ok (i : Fin n) (hi : i∈I) := (Finset.mem_filter.mp hi).2
  have hCert (b : Bool) := many_squares code hinj keep I ok hI b
  have hh := witness_disjoint hF
  have incl := witness_in hF
  refine ⟨?_,H,I,hh,incl,hI,fun i hi b => (hCert b).2 i hi⟩
  have hCard := Finset.card_le_card (Finset.union_subset (incl false) (incl true))
  rw [Finset.card_union_of_disjoint hh] at hCard
  have h0 := (hCert false).1
  have h1 := (hCert true).1
  omega

def rawBank {k n : Nat} (code : Fin n→Word k) (keep : Bool→Fin n→Mask k) : Finset (Finset (Fin (2*k))) :=
    Finset.univ.image (fun entry : Bool × Fin n =>
      Finset.univ.filter (fun l : Fin (2*k) => ∃ j ∈ keep entry.1 entry.2,
        l.val = 2*j.val + (if code entry.2 j then 1 else 0)))

theorem bank_agree {k n : Nat} (code : Fin n→Word k) (keep : Bool→Fin n→Mask k) :
    rawBank code keep = bank code keep := by
  have he (e : Bool×Fin n) :
      (Finset.univ.filter (fun l : Fin (2*k) => ∃ j ∈ keep e.1 e.2,
        l.val=2*j.val+(if code e.2 j then 1 else 0))) = mask (code e.2) (keep e.1 e.2) := by
    ext l
    simp [mem_mask]
  simp [rawBank,bank,he]

end PEqualNP.Outside.L_lib_1760_aux

theorem PEqualNP.Outside.L_lib_1760 :
    let decoder := fun (q d : Nat) (targets : Finset (Finset (Fin (2*q)))) =>
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit, D.size ≤ d ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*q) D ∧
    (∀ g ∈ D.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ T ∈ targets, ∃ w < 2*q+D.size, ∀ l : Fin (2*q),
      (D.wires (List.ofFn (fun h : Fin (2*q) => decide (h = l)))).getD w false = decide (l ∈ T)
∀ k n d : Nat, ∀ code : Fin n → Fin k → Bool,
  let bank := fun (keep : Bool → Fin n → Finset (Fin k)) =>
    Finset.univ.image (fun entry : Bool × Fin n =>
      Finset.univ.filter (fun l : Fin (2*k) => ∃ j ∈ keep entry.1 entry.2,
        l.val = 2*j.val + (if code entry.2 j then 1 else 0)))
  let fits := fun (keep : Bool → Fin n → Finset (Fin k)) =>
    ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j
  Function.Injective code → 2^k + 2 < 2*n →
  (∃ keep, fits keep ∧ decoder k d (bank keep)) →
  (¬ ∃ m : Fin n → Finset (Fin k), fits (fun _ => m) ∧ decoder k d (bank (fun _ => m))) →
  let holes := Finset.univ.filter (fun x : Fin k → Bool => ∀ i, code i ≠ x)
  let flip := fun (x : Fin k → Bool) (a : Fin k) => fun j => if j = a then !(x j) else x j
  10 ≤ holes.card ∧
    ∃ (H : Bool → Finset (Fin k → Bool)) (I : Finset (Fin n)),
      Disjoint (H false) (H true) ∧ (∀ b, H b ⊆ holes) ∧ 5 ≤ I.card ∧
      ∀ i ∈ I, ∀ b : Bool, ∃ a c : Fin k, a ≠ c ∧
        flip (code i) a ∈ H b ∧ flip (code i) c ∈ H b ∧ flip (flip (code i) a) c ∈ H b := by
  dsimp only
  intro k n d code hi hn hOrig hImpossible
  have hH : L_lib_1760_aux.holes code = Finset.univ.filter (fun x : Fin k → Bool => ∀ i, code i ≠ x) := by
    ext z
    simp [L_lib_1760_aux.holes]
  rw [← hH]
  obtain ⟨keep,hf,hD⟩ := hOrig
  change L_lib_1760_aux.Decoder k d (L_lib_1760_aux.rawBank code keep) at hD
  rw [L_lib_1760_aux.bank_agree] at hD
  refine L_lib_1760_aux.main (d := d) code hi hn ⟨keep,hf,hD⟩ ?_
  rintro ⟨m,hf,hD⟩
  apply hImpossible
  refine ⟨m,hf,?_⟩
  change L_lib_1760_aux.Decoder k d (L_lib_1760_aux.rawBank code (fun _ => m))
  rw [L_lib_1760_aux.bank_agree]
  exact hD
