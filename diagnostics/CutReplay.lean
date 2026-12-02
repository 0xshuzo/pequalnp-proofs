import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18541.Complete

open PEqualNP.CircuitLowerBounds

def fw {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) : List α :=
  gs.foldl (fun w g => w ++ [f w g]) init

lemma fw_nil {α : Type} (f : List α → Gate → α) (init : List α) : fw f [] init = init := rfl

lemma fw_cons {α : Type} (f : List α → Gate → α) (g : Gate) (gs : List Gate) (init : List α) :
    fw f (g :: gs) init = fw f gs (init ++ [f init g]) := rfl

lemma fw_append {α : Type} (f : List α → Gate → α) (gs hs : List Gate) (init : List α) :
    fw f (gs ++ hs) init = fw f hs (fw f gs init) := by
  simp [fw, List.foldl_append]

lemma fw_snoc {α : Type} (f : List α → Gate → α) (gs : List Gate) (g : Gate) (init : List α) :
    fw f (gs ++ [g]) init = fw f gs init ++ [f (fw f gs init) g] := by
  rw [fw_append]; rfl

lemma fw_length {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) :
    (fw f gs init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [fw_nil]
  | cons g gs ih => rw [fw_cons, ih]; simp; omega

lemma fw_prefix {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) :
    ∃ r, fw f gs init = init ++ r := by
  induction gs generalizing init with
  | nil => exact ⟨[], by simp [fw_nil]⟩
  | cons g gs ih =>
    obtain ⟨r, hr⟩ := ih (init ++ [f init g])
    exact ⟨[f init g] ++ r, by rw [fw_cons, hr]; simp⟩

lemma getD_append_left' {α : Type} (l r : List α) (i : ℕ) (d : α) (h : i < l.length) :
    (l ++ r).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_take' {α : Type} (l : List α) (m i : ℕ) (d : α) :
    (l.take m).getD i d = if i < m then l.getD i d else d := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

lemma fw_take {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) (j : ℕ)
    (hj : j ≤ gs.length) :
    (fw f gs init).take (init.length + j) = fw f (gs.take j) init := by
  have h := List.take_append_drop j gs
  conv_lhs => rw [← h, fw_append]
  obtain ⟨r, hr⟩ := fw_prefix f (gs.drop j) (fw f (gs.take j) init)
  rw [hr]
  have hl : (fw f (gs.take j) init).length = init.length + j := by
    rw [fw_length]; simp; omega
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

lemma fw_getD_gate {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) (j : ℕ)
    (hj : j < gs.length) (d : α) :
    (fw f gs init).getD (init.length + j) d =
      f ((fw f gs init).take (init.length + j)) gs[j] := by
  rw [fw_take f gs init j hj.le]
  have h : gs = gs.take j ++ [gs[j]] ++ gs.drop (j + 1) := by
    simp
  conv_lhs => rw [h, fw_append, fw_snoc]
  obtain ⟨r, hr⟩ := fw_prefix f (gs.drop (j + 1)) (fw f (gs.take j) init ++ [f (fw f (gs.take j) init) gs[j]])
  rw [hr]
  have hl : (fw f (gs.take j) init).length = init.length + j := by
    rw [fw_length]; simp; omega
  rw [getD_append_left' _ _ _ _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, hl]

open PEqualNP.MetaComplexity.NestedCover PEqualNP.ReadTwo

private def evalOne (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => w.getD i false)

private theorem gate_eq {n : Nat} {C : Circuit} (ao : PEqualNP.TopForm.IsAO2 n C)
    (x : Fin n → Bool) (j : Nat) (hj : j < C.gates.length) :
    wval C x (n+j) = (gateAt C j).op.eval ((gateAt C j).inputs.map (wval C x)) := by
  have h := fw_getD_gate evalOne C.gates (List.ofFn x) j hj false
  simp only [List.length_ofFn] at h
  have hg : gateAt C j = C.gates[j] := by simp [gateAt, List.getD_eq_getElem?_getD, hj]
  change (fw evalOne C.gates (List.ofFn x)).getD (n+j) false = _
  rw [h]
  unfold evalOne
  rw [← hg]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [getD_take', if_pos (ao.2.1 j hj i hi)]
  rfl

private theorem input {n : ℕ} (C : Circuit) (x : Fin n → Bool) (a : Fin n) : wval C x a.val = x a := by
  obtain ⟨r,hr⟩ := fw_prefix evalOne C.gates (List.ofFn x)
  change (fw evalOne C.gates (List.ofFn x)).getD a.val false = _
  rw [hr,getD_append_left' _ _ _ _ (by simpa using a.isLt)]
  simp [List.getD_eq_getElem?_getD,a.isLt]

open PEqualNP.TopForm PEqualNP.BlindGate PEqualNP.HeptadCover

open PEqualNP.TopForm PEqualNP.BlindGate
namespace Marker
def single {n : ℕ} (a : Fin n) (i : Fin n) := decide (i=a)
def outside {n : ℕ} (T : Finset (Fin n)) (i : Fin n) := decide (i∉T)
def dark {n : ℕ} (C : Circuit) (T : Finset (Fin n)) (w : ℕ) := wireValue C n (outside T) w=false
def span {n : ℕ} (C : Circuit) (T : Finset (Fin n)) (w : ℕ) :=
  T.filter (fun i=>wireValue C n (single i) w=true)
def IsOr (n : ℕ) (C : Circuit) (w : ℕ) := n ≤ w ∧ (gateAt C (w-n)).op=.or
theorem binary {n : ℕ} {C : Circuit} (hm : IsAO2 n C) {w : ℕ} (lo : n≤w) (hi : w<n+C.size) :
    ∃ a b, a<w ∧ b<w ∧
      (((gateAt C (w-n)).op=.or ∧ ∀ x, wireValue C n x w=(wireValue C n x a || wireValue C n x b)) ∨
       ((gateAt C (w-n)).op=.and ∧ ∀ x, wireValue C n x w=(wireValue C n x a && wireValue C n x b))) := by
  let j := w-n
  have hj : j<C.gates.length := by change w<n+C.gates.length at hi;dsimp [j];omega
  have ew : n+j=w := by dsimp [j];omega
  have hg : gateAt C j∈C.gates := by
    have e : gateAt C j=C.gates[j] := by simp [gateAt,List.getD_eq_getElem?_getD,hj]
    rw [e];exact List.getElem_mem hj
  have len := hm.2.2 (gateAt C j) hg
  have pair : ∃ a b,(gateAt C j).inputs=[a,b] := by
    cases h:(gateAt C j).inputs with
    | nil => simp [h] at len
    | cons a t =>
      cases t with
      | nil => simp [h] at len
      | cons b z =>
        have zz : z=[] := List.length_eq_zero_iff.mp (by simp [h] at len;omega)
        subst z; exact ⟨_,_,rfl⟩
  obtain ⟨a,b,ab⟩ := pair
  refine ⟨a,b,?_,?_,?_⟩
  · rw [←ew];exact hm.2.1 j hj a (by simp [ab])
  · rw [←ew];exact hm.2.1 j hj b (by simp [ab])
  rcases hm.1 _ hg with ha|ho
  · right;refine ⟨ha,?_⟩
    intro x;have gg:=gate_eq hm x j hj
    rw [ew,ab,ha] at gg
    simpa only [wireValue,GateOp.eval,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id_eq,Bool.and_true] using gg
  · left;refine ⟨ho,?_⟩
    intro x;have gg:=gate_eq hm x j hj
    rw [ew,ab,ho] at gg
    simpa only [wireValue,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false] using gg

theorem raw_one {n : ℕ} (C : Circuit) (T : Finset (Fin n)) {w : ℕ} (lo : w<n) :
    (span C T w).card ≤ 1 := by
  let s : Fin n := ⟨w,lo⟩
  have hs : span C T w⊆{s} := by
    intro i hi
    have a := (Finset.mem_filter.mp hi).2
    change wval C (single i) s.val=true at a
    rw [input] at a
    simpa [single,eq_comm] using a
  simpa using Finset.card_le_card hs

theorem firstOr {n : ℕ} {C : Circuit} (hm : IsAO2 n C) (T : Finset (Fin n)) (k w : ℕ)
    (k2 : 2≤k) (hi : w<n+C.size) (dw : dark C T w) (sw : k≤(span C T w).card)
    (prior : ∀ j, j<w → dark C T j → (span C T j).card<k) :
    IsOr n C w ∧ (span C T w).card ≤ 2*(k-1) := by
  have lo : n≤w := by by_contra! h; have := raw_one C T h;omega
  obtain ⟨a,b,ha,hb,(⟨op,ev⟩ | ⟨op,ev⟩)⟩ := binary hm lo hi
  · have d : dark C T a ∧ dark C T b := by
      change wireValue C n (outside T) w=false at dw
      rw [ev] at dw
      exact Bool.or_eq_false_iff.mp dw
    have ss : span C T w = span C T a ∪ span C T b := by
      ext i
      simp only [span,Finset.mem_filter,Finset.mem_union,ev,Bool.or_eq_true]
      tauto
    have av:=prior a ha d.1
    have bv:=prior b hb d.2
    refine ⟨⟨lo,op⟩,?_⟩
    rw [ss]
    have := Finset.card_union_le (span C T a) (span C T b)
    omega
  · have d : dark C T a ∨ dark C T b := by
      change wireValue C n (outside T) w=false at dw
      rw [ev] at dw
      cases h:wireValue C n (outside T) a <;> cases k':wireValue C n (outside T) b <;> simp_all [dark]
    have s : span C T w⊆span C T a ∧ span C T w⊆span C T b := by
      constructor <;> intro i hi <;> simp only [span,Finset.mem_filter,ev,Bool.and_eq_true] at hi ⊢ <;> tauto
    rcases d with d|d
    · have := Finset.card_le_card s.1;have := prior a ha d;omega
    · have := Finset.card_le_card s.2;have := prior b hb d;omega

def Eligible {n : ℕ} (C : Circuit) (T : Finset (Fin n)) (k w : ℕ) := dark C T w ∧ k≤(span C T w).card
theorem earliest {n : ℕ} {C : Circuit} (hm : IsAO2 n C) (T : Finset (Fin n)) (k t : ℕ)
    (k2 : 2≤k) (bound : t<n+C.size) (ready : Eligible C T k t) :
    ∃ w, w≤t ∧ IsOr n C w ∧ dark C T w ∧ k≤(span C T w).card ∧ (span C T w).card≤2*(k-1) := by
  classical
  have found : ∃ j, Eligible C T k j := ⟨t,ready⟩
  let w := Nat.find found
  have ok : Eligible C T k w := Nat.find_spec found
  have le : w≤t := Nat.find_min' found ready
  have early (i : ℕ) (hi : i<w) (d : dark C T i) : (span C T i).card<k := by
    by_contra! too
    have e : Eligible C T k i := ⟨d,too⟩
    have := Nat.find_min' found e
    change w≤i at this
    omega
  have ⟨o,up⟩ := firstOr hm T k w k2 (by omega) ok.1 ok.2 early
  exact ⟨w,le,o,ok.1,ok.2,up⟩
theorem triple {n : ℕ} {C : Circuit} (hm : IsAO2 n C) (T : Finset (Fin n)) (three : T.card=3)
    (t : ℕ) (bound : t<n+C.size) (ready : Eligible C T 3 t) :
    ∃ p m, p<m ∧ m≤t ∧ IsOr n C p ∧ IsOr n C m ∧
      dark C T p ∧ dark C T m ∧ (span C T p).card=2 ∧ span C T m=T := by
  obtain ⟨m,mt,om,dm,sem,_⟩ := earliest hm T 3 t (by decide) bound ready
  have sm : span C T m=T := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  obtain ⟨p,pm,op,dp,sep,up⟩ := earliest hm T 2 m (by decide) (by omega) ⟨dm,by omega⟩
  have two : (span C T p).card=2 := by omega
  have ne : p≠m := by intro h;rw [h,sm,three] at two;contradiction
  exact ⟨p,m,by omega,mt,op,om,dp,dm,two,sm⟩
end Marker
end PEqualNP.Outside.L_meta_18541.Complete
namespace PEqualNP.Outside.L_meta_18541.Complete.Marker
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm PEqualNP.BlindGate
abbrev Signal (n : ℕ) := (Fin n→Bool)→Bool
def sig {n : ℕ} (C : Circuit) (w : ℕ) : Signal n := fun x=>wireValue C n x w
inductive Build {n : ℕ} (base : Set (Signal n)) : ℕ → Set (Signal n) → Prop
| start : Build base 0 base
| either {k R} (h : Build base k R) (a b : Signal n) (ha : a∈R) (hb : b∈R) :
    Build base (k+1) (insert (fun x=>a x || b x) R)
| both {k R} (h : Build base k R) (a b : Signal n) (ha : a∈R) (hb : b∈R) :
    Build base (k+1) (insert (fun x=>a x && b x) R)
def grants {n : ℕ} (C : Circuit) (J : Finset ℕ) : Set (Signal n) :=
  {z | (∃ i : Fin n,z=fun x=>x i) ∨ ∃ j∈J,z=sig C (n+j)}
def price (J : Finset ℕ) (j : ℕ) := ((Finset.range j)\J).card
theorem nextIn {J : Finset ℕ} {j : ℕ} (h : j∈J) : price J (j+1)=price J j := by
  have eq : Finset.range (j+1)\J=Finset.range j\J := by
    ext x; simp only [Finset.mem_sdiff,Finset.mem_range]
    by_cases same:x=j
    · subst x;simp [h]
    · omega
  rw [price,eq];rfl
theorem nextOut {J : Finset ℕ} {j : ℕ} (h : j∉J) : price J (j+1)=price J j+1 := by
  have eq : Finset.range (j+1)\J=insert j (Finset.range j\J) := by
    ext x;simp only [Finset.mem_sdiff,Finset.mem_range,Finset.mem_insert]
    by_cases same:x=j
    · subst x;simp [h]
    · omega
  unfold price
  rw [eq,Finset.card_insert_of_notMem (by simp)]
theorem replay {n : ℕ} (C : Circuit) (hm : IsAO2 n C) (J : Finset ℕ) (t : ℕ)
    (ht : t≤C.size) : ∃ R, Build (grants C J) (price J t) R ∧
      grants C J⊆R ∧ ∀ w, w<n+t → @sig n C w ∈ R := by
  induction t with
  | zero =>
    refine ⟨grants C J,?_,fun _ h=>h,?_⟩
    · simpa [price] using (Build.start (base:=@grants n C J))
    · intro w hw
      have hw' : w<n := by omega
      left
      exact ⟨⟨w,hw'⟩,funext (fun x=>input C x ⟨w,hw'⟩)⟩
  | succ t ih =>
    obtain ⟨R,build,base,stock⟩ := ih (by omega)
    by_cases given : t∈J
    · refine ⟨R,?_,base,?_⟩
      · rw [nextIn given];exact build
      · intro w hw
        by_cases small : w<n+t
        · exact stock w small
        · have eq : w=n+t := by omega
          apply base
          exact Or.inr ⟨t,given,congrArg (fun w=>@sig n C w) eq⟩
    · obtain ⟨a,b,ha,hb,(⟨op,ev⟩ | ⟨op,ev⟩)⟩ := binary hm (by omega : n≤n+t) (by omega : n+t<n+C.size)
      · let Q : Signal n := fun x => (sig C a x || sig C b x)
        have eq : sig C (n+t)=Q := funext ev
        refine ⟨insert Q R,by rw [nextOut given];exact Build.either build _ _ (stock a ha) (stock b hb),?_,?_⟩
        · intro z hz; exact Set.mem_insert_of_mem _ (base hz)
        · intro w hw
          by_cases small : w<n+t
          · exact Set.mem_insert_of_mem _ (stock w small)
          · have nw : w=n+t := by omega
            rw [nw,eq];exact Set.mem_insert _ _
      · let Q : Signal n := fun x => (sig C a x && sig C b x)
        have eq : sig C (n+t)=Q := funext ev
        refine ⟨insert Q R,by rw [nextOut given];exact Build.both build _ _ (stock a ha) (stock b hb),?_,?_⟩
        · intro z hz; exact Set.mem_insert_of_mem _ (base hz)
        · intro w hw
          by_cases small : w<n+t
          · exact Set.mem_insert_of_mem _ (stock w small)
          · have nw : w=n+t := by omega
            rw [nw,eq];exact Set.mem_insert _ _
theorem freeEight {n : ℕ} {C : Circuit} (hm : IsAO2 n C) (cap : C.size≤50) (J : Finset ℕ)
    (slots : J.card=8) (valid : ∀ j∈J,j<C.size) (o : ℕ) (ho : o<n+C.size) :
    ∃ k≤42,∃ R,Build (@grants n C J) k R ∧ @sig n C o ∈ R := by
  obtain ⟨R,hr,_,h⟩ := replay C hm J C.size le_rfl
  have su : J⊆Finset.range C.size := fun j hj=>Finset.mem_range.mpr (valid j hj)
  have pay : price J C.size=C.size-8 := by
    rw [price,Finset.card_sdiff_of_subset su,slots,Finset.card_range]
  exact ⟨_,by omega,R,hr,h o ho⟩
end PEqualNP.Outside.L_meta_18541.Complete.Marker
