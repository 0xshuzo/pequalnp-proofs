import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171437_aux.Graph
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


end RepReads
def row (n : ℕ) : ℕ := n * (n - 1) / 2

theorem row_mono : Monotone row := by
  intro a b h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem row_succ (n : ℕ) : row (n + 1) = row n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold row
    rw [show n.succ + 1 - 1 = n.succ by omega, Nat.succ_sub_one]
    change ((n + 1 + 1) * (n + 1)) / 2 = ((n + 1) * n) / 2 + (n + 1)
    rw [show (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring]
    omega

def edge {n : ℕ} (a b : Fin n) (hab : a < b) : Fin (row n) :=
  ⟨row b.val + a.val, by
    have h₁ : b.val + 1 ≤ n := b.isLt
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hab _) h₂⟩

theorem edge_inj {n : ℕ} {a b c d : Fin n} {hab : a < b} {hcd : c < d}
    (h : edge a b hab = edge c d hcd) : a = c ∧ b = d := by
  have e : row b.val + a.val = row d.val + c.val := congrArg Fin.val h
  have sep : ∀ {i j k : Fin n}, i < j → j < k → row j.val + i.val < row k.val := by
    intro i j k hij hjk
    have h₁ : j.val + 1 ≤ k.val := hjk
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hij _) h₂
  have hbd : b = d := by
    rcases lt_trichotomy b d with hb | hb | hb
    · have := sep hab hb
      omega
    · exact hb
    · have := sep hcd hb
      omega
  subst d
  exact ⟨Fin.ext (by omega), rfl⟩

def Clique (n k : ℕ) (x : Fin (row n) → Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ hab : a < b, x (edge a b hab) = true

theorem clique_iff {n k : ℕ} (x : Fin (row n) → Bool) :
    Clique n k x ↔ (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S,
      (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  constructor <;> rintro ⟨S, hS, h⟩ <;> refine ⟨S, hS, ?_⟩ <;> intro a ha b hb hab
  · change (List.ofFn x).getD (edge a b hab).val false = true
    simpa using h a ha b hb hab
  · have h' := h a ha b hb hab
    change (List.ofFn x).getD (edge a b hab).val false = true at h'
    simpa using h'

abbrev Colorable {n : ℕ} (c : ℕ) (x : Fin (row n)→Bool) :=
  ∃ f : Fin n→Fin c,∀ (a b : Fin n) (hab : a<b),x (edge a b hab)=true → f a≠f b

theorem edge_surj (n : ℕ) (i : Fin (row n)) : ∃ a b : Fin n,∃ p:a<b,edge a b p=i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    by_cases h : i.val<row n
    · obtain ⟨a,b,p,e⟩:=ih ⟨_,h⟩
      refine ⟨a.castSucc,b.castSucc,p,Fin.ext ?_⟩
      exact (congrArg (fun z : Fin (row n)=>z.val) e)
    · have lt : i.val<row n+n := lt_of_lt_of_eq i.isLt (row_succ n)
      let a : Fin (n+1) := ⟨i-row n,by omega⟩
      let b : Fin (n+1) := Fin.last n
      have p : a<b := by change i.val-row n<n;omega
      exact ⟨a,b,p,Fin.ext (show row n+(i.val-row n)=i.val by omega)⟩

theorem switch {v k : ℕ} (hk : 2≤k) (kv : k≤v) (d : Fin (row v)) :
    ∃ x y : Fin (row v)→Bool,Clique v k x ∧ Colorable (k-1) y ∧ x d=true ∧ y d=false ∧ ∀p,p≠d → x p=y p := by
  classical
  obtain ⟨a,b,p,rfl⟩:=edge_surj v d
  let U : Finset (Fin v):={a,b}
  have us : U.card=2 := by simp [U,p.ne]
  have lo : k-U.card ≤ (Finset.univ \ U).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U)]
    simp;omega
  obtain ⟨E,sub,sz⟩:=Finset.exists_subset_card_eq lo
  let K:=U ∪ E
  have dk : Disjoint U E := Finset.disjoint_left.mpr (fun i hu he=>(Finset.mem_sdiff.mp (sub he)).2 hu)
  have sk : K.card=k := by rw [show K=U∪E from rfl,Finset.card_union_of_disjoint dk,sz,us];omega
  have ha : a∈K := Finset.mem_union_left _ (by simp [U])
  have hb : b∈K := Finset.mem_union_left _ (by simp [U])
  let x : Fin (row v)→Bool:=fun w=>decide (∃i∈K,∃j∈K,∃h : i<j,edge i j h=w)
  let y : Fin (row v)→Bool:=fun w=>if w=edge a b p then false else x w
  have clique : Clique v k x:=⟨K,sk,fun i hi j hj r=>by simp [x];exact ⟨i,hi,j,hj,r,rfl⟩⟩
  have on : x (edge a b p)=true := by
    simp [x]
    exact ⟨a,ha,b,hb,p,rfl⟩
  refine ⟨x,y,clique,?_,on,by simp [y],fun w h=>by simp [y,h]⟩
  let Z:=K.erase b
  have zc : Z.card=k-1 := by simp [Z,Finset.card_erase_of_mem hb,sk]
  let enc : Z ≃ Fin (k-1) := Fintype.equivFinOfCardEq (by simpa using zc)
  have az : a∈Z := Finset.mem_erase.mpr ⟨p.ne,ha⟩
  let ind (u : Fin v) : Z := if e:u∈Z then ⟨u,e⟩ else ⟨a,az⟩
  refine ⟨fun u=>enc (ind u),?_⟩
  intro i j r on same
  have raw : x (edge i j r)=true := by
    by_cases h : edge i j r=edge a b p
    · simp [y,h] at on
    · simpa [y,h] using on
  obtain ⟨i',hi,j',hj,w,eq⟩:=(of_decide_eq_true raw)
  obtain ⟨rfl,rfl⟩:=edge_inj eq
  have eqv := congrArg Subtype.val (enc.injective same)
  by_cases left : i'=b <;> by_cases right : j'=b
  · exact r.ne (left.trans right.symm)
  · have jz : j'∈Z := Finset.mem_erase.mpr ⟨right,hj⟩
    have iz : i'∉Z := by simp [Z,left]
    have h : a=j' := by simpa [ind,iz,jz] using eqv
    have lt : b<a := left ▸ h.symm ▸ r
    exact (Nat.not_lt_of_ge p.le) lt
  · have iz : i'∈Z := Finset.mem_erase.mpr ⟨left,hi⟩
    have jz : j'∉Z := by simp [Z,right]
    have h : i'=a := by simpa [ind,iz,jz] using eqv
    subst i';subst j'
    simp [y] at on
  · have iz : i'∈Z := Finset.mem_erase.mpr ⟨left,hi⟩
    have jz : j'∈Z := Finset.mem_erase.mpr ⟨right,hj⟩
    exact r.ne (by simpa [ind,iz,jz] using eqv)


namespace Mono
def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stp x := rfl

theorem len_foldl : ∀ (gs : List Gate) (w : List Bool), (gs.foldl stp w).length = w.length + gs.length
  | [], w => by simp
  | g :: gs, w => by
    rw [List.foldl_cons, len_foldl gs]; simp [stp]; omega

theorem getD_snoc_lt (w : List Bool) (v : Bool) (i : ℕ) (h : i < w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (w : List Bool) (v : Bool) :
    (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ge (w : List Bool) (i : ℕ) (h : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_foldl_lt : ∀ (gs : List Gate) (w : List Bool) (i : ℕ), i < w.length →
    (gs.foldl stp w).getD i false = w.getD i false
  | [], w, i, _ => rfl
  | g :: gs, w, i, h => by
    rw [List.foldl_cons, getD_foldl_lt gs (stp w g) i (by simp [stp]; omega)]
    exact getD_snoc_lt _ _ _ h

def MonoGate (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

def LeW (w1 w2 : List Bool) : Prop := ∀ i, w1.getD i false = true → w2.getD i false = true

theorem eval_mono (g : Gate) (hg : MonoGate g) (w1 w2 : List Bool) (h : LeW w1 w2) :
    g.op.eval (g.inputs.map fun i => w1.getD i false) = true →
    g.op.eval (g.inputs.map fun i => w2.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval]
  · simp only [List.all_eq_true, List.mem_map]
    rintro H b ⟨i, hi, rfl⟩
    have := H _ ⟨i, hi, rfl⟩
    simpa using h i (by simpa using this)
  · simp only [List.any_eq_true, List.mem_map]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by simpa using h i (by simpa using hb)⟩

theorem foldl_mono : ∀ (gs : List Gate), (∀ g ∈ gs, MonoGate g) → ∀ (w1 w2 : List Bool),
    w1.length = w2.length → LeW w1 w2 → LeW (gs.foldl stp w1) (gs.foldl stp w2)
  | [], _, w1, w2, _, h => h
  | g :: gs, hm, w1, w2, hl, h => by
    simp only [List.foldl_cons]
    apply foldl_mono gs (fun g' hg' => hm g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [stp, hl])
    intro i hi
    simp only [stp] at hi ⊢
    rcases lt_trichotomy i w1.length with h1 | h1 | h1
    · rw [getD_snoc_lt _ _ _ h1] at hi; rw [getD_snoc_lt _ _ _ (hl ▸ h1)]; exact h i hi
    · subst h1; rw [getD_snoc_eq] at hi; rw [hl, getD_snoc_eq]
      exact eval_mono g (hm g (List.mem_cons_self ..)) w1 w2 h hi
    · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem leW_ofFn (n : ℕ) (x y : Fin n → Bool) (h : ∀ i : Fin n, x i = true → y i = true) :
    LeW (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases hin : i < n
  · simp [List.getD_eq_getElem?_getD, hin] at hi ⊢
    exact h ⟨i, hin⟩ hi
  · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

end Mono
end PEqualNP.Outside.L_meta_171437_aux.Graph

namespace PEqualNP.Outside.L_meta_171437_aux.Count

def lift (n : ℕ) (s : Finset (Fin n)) : Fin n→Bool := fun i=>decide (i∈s)

theorem countFn (n : ℕ) (f : Fin n→Bool) :
    (List.ofFn f).count true = (Finset.univ.filter (fun i=>f i=true)).card := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [List.ofFn_succ,List.count_cons]
    have part : (Finset.univ.filter (fun i : Fin (n+1)=>f i=true)) =
        ((Finset.univ.filter (fun i : Fin n=>f i.succ=true)).map (Fin.succEmb _)) ∪
        (if f 0=true then {0} else ∅) := by
      ext i
      refine Fin.cases ?_ (fun j=>?_) i
      · cases h:f 0 <;> simp [h]
      · cases h:f 0 <;> simp [h,Finset.mem_map]
    rw [part,Finset.card_union_of_disjoint,Finset.card_map]
    · rw [ih]
      cases h:f 0 <;> simp [h,Nat.add_comm]
    · apply Finset.disjoint_left.mpr
      intro j hj hj'
      obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hj
      cases h:f 0 <;> simp [h] at hj'

theorem count_lift {n} (s : Finset (Fin n)) : (List.ofFn (lift n s)).count true=s.card := by
  rw [countFn]
  congr 1
  ext
  simp [lift]

theorem build {n} {W : Finset (Fin n)} {j : ℕ} (cap : j≤W.card) :
    ∃ f : Fin n→Bool,(List.ofFn f).count true=j ∧ ∀i,i∉W → f i=false := by
  obtain ⟨U,sub,num⟩:=Finset.exists_subset_card_eq cap
  exact ⟨lift n U,(count_lift U).trans num,fun i ni=>by
    have no : i∉U:=fun u=>ni (sub u)
    simp [lift,no]⟩

theorem switch_count {n} {x y : Fin n→Bool} {i : Fin n}
    (on : x i=true) (off : y i=false) (same : ∀j,j≠i → x j=y j) :
    (List.ofFn x).count true=(List.ofFn y).count true+1 := by
  rw [countFn,countFn]
  let Y:=Finset.univ.filter (fun j=>y j=true)
  have eq : Finset.univ.filter (fun j=>x j=true)=insert i Y := by
    ext j
    by_cases h : j=i
    · simp [h,on]
    · simp [Y,h,same j h]
  rw [eq,Finset.card_insert_of_notMem (by simp [Y,off])]
end PEqualNP.Outside.L_meta_171437_aux.Count

namespace PEqualNP.Outside.L_meta_171437_aux.Graph
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_171437_aux.Count

def Level {v : ℕ} (k P : ℕ) (C : Circuit) : Prop :=
  ∀ x : Fin (row v)→Bool, ∀ y : Fin P→Bool,
    (List.ofFn x++List.ofFn y).count true=row v →
    (C.eval (List.ofFn x++List.ofFn y)=true ↔ Clique v k x)

theorem separate {n k} {x : Fin (row n)→Bool} (hk : 0<k) (neg : Colorable (n:=n) (k-1) x) :
    ¬Clique n k x := by
  obtain ⟨f,hf⟩:=neg
  rintro ⟨K,card,yes⟩
  have less : (Finset.univ : Finset (Fin (k-1))).card<K.card := by simp [card];omega
  obtain ⟨i,hi,j,hj,ne,same⟩:=Finset.exists_ne_map_eq_of_card_lt_of_maps_to less
    (f:=f) (fun a _=>Finset.mem_univ (f a))
  rcases lt_or_gt_of_ne ne with e|e
  · exact hf i j e (yes i hi j hj e) same
  · exact hf j i e (yes j hj i hi e) same.symm

theorem list_mono (C : Circuit) (leg : Monotone2 C) {x y : List Bool}
    (len : x.length=y.length) (ord : Mono.LeW x y) (yes : C.eval x=true) : C.eval y=true := by
  have h : ∀g∈C.gates,Mono.MonoGate g := by
    intro g hg
    simpa [Mono.MonoGate,Set.mem_insert_iff,Set.mem_singleton_iff] using (leg g hg).1
  exact Mono.foldl_mono C.gates h x y len ord C.output yes

theorem graph_reads {v k P} (C : Circuit) (leg : Monotone2 C) (h : Level (v:=v) k P C)
    (hk : 2≤k) (kv : k≤v) (pad : row v≤P) (S : Finset ℕ)
    (ctrl : ∀x y : List Bool,x.length=row v+P → y.length=row v+P →
      (∀i∈S,x.getD i false=y.getD i false) → C.eval x=C.eval y) :
    Finset.range (row v)⊆S := by
  classical
  rintro i mem
  have d := Finset.mem_range.mp mem
  by_contra miss
  obtain ⟨x,z,pos,neg,on,off,same⟩:=switch hk kv ⟨i,d⟩
  have step:=switch_count on off same
  let N:=(List.ofFn x).count true
  have nlo : 0<N := by dsimp [N];omega
  have nhi : N≤row v := by simpa [N] using List.count_le_length (l:=List.ofFn x) (a:=true)
  have cap : row v-N+1≤P := by omega
  have sizeW : row v-N≤(Finset.univ : Finset (Fin P)).card := by simp;omega
  obtain ⟨U,_,sz⟩:=Finset.exists_subset_card_eq sizeW
  have one : U≠Finset.univ := by intro e; have := congrArg Finset.card e; simp [sz] at this;omega
  obtain ⟨j,out⟩:=Finset.exists_notMem_of_ne_univ one
  let a:=lift P U
  let b:=lift P (insert j U)
  have small : (List.ofFn a).count true=row v-N := (count_lift U).trans sz
  have big : (List.ofFn b).count true=row v-N+1 := by
    rw [show b=lift P (insert j U) from rfl,count_lift,Finset.card_insert_of_notMem out,sz]
  have yes:= (h x a (by rw [List.count_append,small];change N+(row v-N)=row v;omega)).mpr pos
  have falseZ : ¬C.eval (List.ofFn z++List.ofFn b)=true := by
    intro yesZ
    apply separate (by omega) neg
    apply (h z b _).mp yesZ
    rw [List.count_append,big]
    change (List.ofFn z).count true+(row v-(List.ofFn x).count true+1)=row v
    dsimp [N] at *;omega
  have changeG := ctrl (List.ofFn x++List.ofFn a) (List.ofFn z++List.ofFn a) (by simp) (by simp)
    (fun j hj=>by
      by_cases past : j<row v
      · have e:=same ⟨j,past⟩ (by intro eq; have sameIdx : j=i:=congrArg Fin.val eq;exact miss (sameIdx ▸ hj))
        simpa [List.getD_eq_getElem?_getD,List.getElem?_append,past] using e
      · simp [List.getD_eq_getElem?_getD,List.getElem?_append,past])
  apply falseZ
  apply list_mono C leg (by simp) _ (changeG ▸ yes)
  intro p hp
  by_cases inside : p<row v
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_append,inside] using hp
  · by_cases idx : p-row v<P
    · simpa [List.getD_eq_getElem?_getD,List.getElem?_append,inside,idx,a,b,lift] using
        (Finset.mem_insert_of_mem (a:=j) (show (⟨p-row v,idx⟩:Fin P)∈U by
           simpa [List.getD_eq_getElem?_getD,List.getElem?_append,inside,idx,a,lift] using hp))
    · simp [List.getD_eq_getElem?_getD,List.getElem?_append,inside,idx] at hp

end PEqualNP.Outside.L_meta_171437_aux.Graph
