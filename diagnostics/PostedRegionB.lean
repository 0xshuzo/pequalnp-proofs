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
  have missing : ∃j,j∉U := by
    by_contra! all
    apply one
    apply Finset.eq_univ_of_forall
    exact all
  obtain ⟨j,out⟩:=missing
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
        ((show (⟨p-row v,idx⟩ : Fin P) ∈ insert j U from Finset.mem_insert_of_mem (show (⟨p-row v,idx⟩:Fin P)∈U by
           simpa [List.getD_eq_getElem?_getD,List.getElem?_append,inside,idx,a,lift] using hp)))
    · simp [List.getD_eq_getElem?_getD,List.getElem?_append,inside,idx] at hp

end PEqualNP.Outside.L_meta_171437_aux.Graph

namespace PEqualNP.Outside.L_meta_171437_aux.Graph
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def extend {w m : ℕ} (z : Fin (row w)→Bool) (i : Fin (row m)) : Bool :=
  if h:i.val<row w then z ⟨i,h⟩ else false

theorem prefix_clique {w m k : ℕ} (sub : w≤m) (hk : 2≤k) (z : Fin (row w)→Bool) :
    Clique m k (extend z) ↔ Clique w k z := by
  classical
  let inc : Fin w ↪ Fin m := ⟨fun i=>i.castLE sub,fun _ _ e=>Fin.ext (congrArg (fun x : Fin m=>x.val) e)⟩
  have eq (a b : Fin w) (p : a<b) :
      extend (m:=m) z (edge (inc a) (inc b) p)=z (edge a b p) := by
    have sm := (edge a b p).isLt
    have lt : (edge (inc a) (inc b) p).val<row w:=sm
    simp only [extend,dif_pos lt]
    rfl
  constructor
  · rintro ⟨K,num,adj⟩
    have bound (a : Fin m) (aa : a∈K) : a.val<w := by
      by_contra no
      have other : ∃b∈K,b≠a := by
        obtain ⟨c,hc,d,hd,ne⟩:=Finset.one_lt_card.mp (show 1<K.card by omega)
        by_cases h:c=a
        · exact ⟨d,hd,fun e=>ne (h.trans e.symm)⟩
        · exact ⟨c,hc,h⟩
      obtain ⟨b,bb,diff⟩:=other
      rcases lt_or_gt_of_ne diff with p|p
      · have yes:=adj b bb a aa p
        have big : row w≤(edge b a p).val := by
          change row w≤row a.val+b.val
          exact le_trans (row_mono (by omega)) (Nat.le_add_right _ _)
        simp [extend,not_lt.mpr big] at yes
      · have yes:=adj a aa b bb p
        have big : row w≤(edge a b p).val := by
          change row w≤row b.val+a.val
          exact le_trans (row_mono (by omega)) (Nat.le_add_right _ _)
        simp [extend,not_lt.mpr big] at yes
    let pack : K ↪ Fin w := ⟨fun a=>⟨a.val.val,bound a.val a.property⟩,fun a b e=>by
      apply Subtype.ext;apply Fin.ext;exact congrArg (fun x : Fin w=>x.val) e⟩
    refine ⟨Finset.univ.map pack,by simpa using num,?_⟩
    intro a ha b hb p
    obtain ⟨aa,_,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨bb,_,rfl⟩:=Finset.mem_map.mp hb
    exact (eq (pack aa) (pack bb) p).symm.trans (adj aa.val aa.property bb.val bb.property p)
  · rintro ⟨K,num,adj⟩
    refine ⟨K.map inc,by simpa using num,?_⟩
    intro a ha b hb p
    obtain ⟨aa,aaK,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨bb,bbK,rfl⟩:=Finset.mem_map.mp hb
    exact (eq aa bb p).trans (adj aa aaK bb bbK p)
end PEqualNP.Outside.L_meta_171437_aux.Graph

namespace PEqualNP.Outside.L_meta_171437_aux.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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


end PEqualNP.Outside.L_meta_171437_aux.Helpers
namespace PEqualNP.Outside.L_meta_171437_aux.Rewire
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_171437_aux.Helpers in
theorem restrictCircuit {n m : ℕ} (C : Circuit) (hC : Monotone2 C)
    (f : Fin n → Sum Bool (Fin m)) :
    ∃ Q : Circuit, Monotone2 Q ∧ Q.size ≤ C.size + 2 ∧
      ∀ y : Fin m → Bool,
        Q.eval (List.ofFn y) = C.eval (List.ofFn (fun i => (f i).elim id y)) := by
  let ren (i : ℕ) : ℕ :=
    if h : i < n then
      (f ⟨i, h⟩).elim (fun b => if b then m else m + 1) Fin.val
    else m + 2 + (i - n)
  let gate (g : Gate) : Gate := ⟨g.op, g.inputs.map ren⟩
  let gt : Gate := ⟨GateOp.and, []⟩
  let gf : Gate := ⟨GateOp.or, []⟩
  refine ⟨⟨gt :: gf :: C.gates.map gate, ren C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    change g ∈ gt :: gf :: C.gates.map gate at hg
    simp only [List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | rfl | ⟨a, ha, rfl⟩
    · simp [gt]
    · simp [gf]
    · simpa [gate] using hC a ha
  · change (gt :: gf :: C.gates.map gate).length ≤ C.gates.length + 2
    simp
  · intro y
    have replay : ∀ (gs : List Gate) (u w : List Bool),
        n ≤ w.length → u.length + n = w.length + (m + 2) →
        (∀ i, u.getD (ren i) false = w.getD i false) →
        ∀ i, ((gs.map gate).foldl stp u).getD (ren i) false =
          (gs.foldl stp w).getD i false := by
      intro gs
      induction gs with
      | nil => intro u w _ _ h i; exact h i
      | cons g gs ih =>
        intro u w hw hlen h i
        let b := g.op.eval (g.inputs.map fun j => w.getD j false)
        have hmap : (gate g).inputs.map (fun j => u.getD j false) =
            g.inputs.map (fun j => w.getD j false) := by
          change (g.inputs.map ren).map (fun j => u.getD j false) = _
          rw [List.map_map]
          exact congrArg (fun k : ℕ → Bool => g.inputs.map k) (funext h)
        have hstep : stp u (gate g) = u ++ [b] := by
          change u ++ [g.op.eval ((gate g).inputs.map fun j => u.getD j false)] = _
          rw [hmap]
        simp only [List.map_cons, List.foldl_cons, hstep]
        change ((gs.map gate).foldl stp (u ++ [b])).getD (ren i) false =
          (gs.foldl stp (w ++ [b])).getD i false
        apply ih (u ++ [b]) (w ++ [b])
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_append, List.length_singleton]; omega
        · intro j
          have hren : j < n → ren j < m + 2 := by
            intro hj
            simp only [ren, dif_pos hj]
            cases f ⟨j, hj⟩ with
            | inl a => cases a <;> simp <;> omega
            | inr a => exact Nat.lt_trans a.isLt (by omega)
          have hshift : n ≤ j → ren j + n = m + 2 + j := by
            intro hj
            simp only [ren, dif_neg (Nat.not_lt_of_ge hj)]
            omega
          by_cases hj : j < w.length
          · have hu : ren j < u.length := by
              by_cases hn : j < n
              · have := hren hn
                omega
              · have := hshift (by omega)
                omega
            rw [getD_snoc_lt _ _ _ hu, getD_snoc_lt _ _ _ hj, h]
          · have hs := hshift (by omega)
            by_cases he : j = w.length
            · have hu : ren j = u.length := by omega
              rw [hu, he, getD_snoc_eq, getD_snoc_eq]
            · have hu : (u ++ [b]).length ≤ ren j := by
                simp only [List.length_append, List.length_singleton]; omega
              have hw' : (w ++ [b]).length ≤ j := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [getD_ge _ _ hu, getD_ge _ _ hw']
    have base : ∀ i,
        (((List.ofFn y) ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y)).getD i false := by
      intro i
      let u := List.ofFn y
      let w := List.ofFn (fun j => (f j).elim id y)
      have hu : u.length = m := List.length_ofFn
      have hw : w.length = n := List.length_ofFn
      change ((u ++ [true]) ++ [false]).getD (ren i) false = w.getD i false
      by_cases hi : i < n
      · have hi' : i < w.length := by omega
        rw [List.getD_eq_getElem _ _ hi']
        change ((u ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y))[i]'hi'
        rw [List.getElem_ofFn]
        simp only [ren, dif_pos hi]
        cases hf : f ⟨i, hi⟩ with
        | inl a =>
          cases a with
          | false =>
            change ((u ++ [true]) ++ [false]).getD (m + 1) false = false
            have hl : (u ++ [true]).length = m + 1 := by simp [hu]
            rw [← hl, getD_snoc_eq]
          | true =>
            change ((u ++ [true]) ++ [false]).getD m false = true
            have hl : m < (u ++ [true]).length := by simp [hu]
            rw [getD_snoc_lt _ _ _ hl, ← hu, getD_snoc_eq]
        | inr a =>
          change ((u ++ [true]) ++ [false]).getD a.val false = y a
          have ha : a.val < u.length := by rw [hu]; exact a.isLt
          have ha' : a.val < (u ++ [true]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          rw [getD_snoc_lt _ _ _ ha', getD_snoc_lt _ _ _ ha, List.getD_eq_getElem _ _ ha]
          change (List.ofFn y)[a.val]'ha = y a
          rw [List.getElem_ofFn]
      · simp only [ren, dif_neg hi]
        rw [getD_ge w i (by omega), getD_ge _ _ (by simp [hu] <;> omega)]
    change (((gt :: gf :: C.gates.map gate).foldl stp (List.ofFn y))).getD
      (ren C.output) false =
      (C.gates.foldl stp (List.ofFn (fun i => (f i).elim id y))).getD C.output false
    change ((C.gates.map gate).foldl stp ((List.ofFn y ++ [true]) ++ [false])).getD
      (ren C.output) false = _
    exact replay C.gates _ _ (by simp) (by simp <;> omega) base C.output

theorem singletonPack {n m : ℕ} (x : Fin n→Bool) (y : Fin m→Bool) :
    List.ofFn (fun i : Fin (n+m)=>if h:i.val<n then x ⟨i,h⟩ else y ⟨i.val-n,by omega⟩) =
      List.ofFn x++List.ofFn y := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    by_cases bound:i<n
    · simp [List.getElem_append,bound]
    · simp [List.getElem_append,bound]

theorem clamp {g M P : ℕ} (sub : g≤M) (y : Fin P→Bool) (C : Circuit) (hC : Monotone2 C) :
    ∃D : Circuit,Monotone2 D ∧ D.size≤C.size+2 ∧
      ∀z : Fin g→Bool,D.eval (List.ofFn z)=
        C.eval (List.ofFn (fun p : Fin M=>if h:p.val<g then z ⟨p,h⟩ else false)++List.ofFn y) := by
  let f (i : Fin (M+P)) : Sum Bool (Fin g):=
    if h:i.val<M then (if j:i.val<g then .inr ⟨i,j⟩ else .inl false)
    else .inl (y ⟨i.val-M,by omega⟩)
  obtain ⟨D,leg,size,ev⟩:=restrictCircuit C hC f
  refine ⟨D,leg,size,?_⟩
  intro z
  rw [ev,←singletonPack]
  congr 2
  funext i
  by_cases h:i.val<M
  · by_cases j:i.val<g <;> simp [f,h,j]
  · simp [f,h]

end PEqualNP.Outside.L_meta_171437_aux.Rewire

namespace PEqualNP.Outside.L_meta_171437_aux.Pad
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_171437_aux.Graph PEqualNP.Outside.L_meta_171437_aux.Rewire
open PEqualNP.Outside.L_meta_171437_aux.Count

/-- No erased pad position is used by the original graph response. -/
def Ignores {m P : ℕ} (C : Circuit) (U : Finset (Fin P)) :=
  ∀(x : Fin (row m)→Bool) (a b : Fin P→Bool), (∀i,i∉U → a i=b i) →
    C.eval (List.ofFn x++List.ofFn a)=C.eval (List.ofFn x++List.ofFn b)

theorem exact_of_unread {m w k P : ℕ} (wm : w≤m) (mp : row m≤P) (hk : 2≤k)
    (C : Circuit) (leg : Monotone2 C) (lev : Level (v:=m) k P C)
    (U : Finset (Fin P)) (ign : Ignores (m:=m) C U) (enough : row w≤U.card) :
    ∃D : Circuit, Monotone2 D ∧ D.size≤C.size+2 ∧
      ∀z : Fin (row w)→Bool,D.eval (List.ofFn z)=true ↔ Clique w k z := by
  classical
  obtain ⟨U',uu,nn⟩:=Finset.exists_subset_card_eq enough
  have wc:=row_mono wm
  have cap : row m-row w≤(Finset.univ \ U').card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U'),nn]
    simp;omega
  obtain ⟨S,ss,sc⟩:=Finset.exists_subset_card_eq cap
  obtain ⟨D,mono,size,ev⟩:=clamp wc (lift P S) C leg
  refine ⟨D,mono,size,?_⟩
  intro z
  let x : Fin (row m)→Bool := extend z
  let h := (List.ofFn x).count true
  have small : h≤row w := by
    rw [show h=(List.ofFn x).count true from rfl,countFn]
    let f : {i : Fin (row m) // i∈Finset.univ.filter (fun i=>x i=true)} → Fin (row w) := fun i=>⟨i.val.val,by
      have yes: x i.val=true := (Finset.mem_filter.mp i.property).2
      by_contra no
      simp [x,extend,no] at yes⟩
    have inj : Function.Injective f := fun a b e=>Subtype.ext (Fin.ext (congrArg (fun i:Fin (row w)=>i.val) e))
    have hcard := Fintype.card_le_of_injective f inj
    rw [Fintype.card_coe, Fintype.card_fin] at hcard
    exact hcard
  have need : row w-h≤U'.card := by omega
  obtain ⟨V,vU,vc⟩:=Finset.exists_subset_card_eq need
  have sep : Disjoint S V := Finset.disjoint_left.mpr (fun i si vi=>(Finset.mem_sdiff.mp (ss si)).2 (vU vi))
  have same := ign x (lift P S) (lift P (S∪V)) (fun i ni=>by
    have nv : i∉V:=fun vi=>ni (uu (vU vi))
    simp [lift,nv])
  have full : (List.ofFn x++List.ofFn (lift P (S∪V))).count true=row m := by
    rw [List.count_append,count_lift,Finset.card_union_of_disjoint sep,sc,vc]
    change h+(row m-row w+(row w-h))=row m
    omega
  have move := ev z
  change D.eval (List.ofFn z)=C.eval (List.ofFn x++List.ofFn (lift P S)) at move
  rw [move,same]
  exact (lev x _ full).trans (prefix_clique wm hk z)

end PEqualNP.Outside.L_meta_171437_aux.Pad

namespace PEqualNP.Outside.L_meta_171437_aux.Pad
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_171437_aux.Graph

theorem read_floor {m w k P : ℕ} (wm : w≤m) (kw : k≤w) (mp : row m≤P) (hk : 2≤k)
    (C : Circuit) (leg : Monotone2 C) (lev : Level (v:=m) k P C)
    (floor : ∀D : Circuit,Monotone2 D → (∀z : Fin (row w)→Bool,
       D.eval (List.ofFn z)=true ↔ Clique w k z) → C.size+3≤D.size) :
    row m+P-row w≤C.size := by
  classical
  obtain ⟨S,sz,raw⟩:=RepReads.needed (row m+P) C.gates (fun g hg=>(leg g hg).2) {C.output}
  have ctrl (x y : List Bool) (hx : x.length=row m+P) (hy : y.length=row m+P)
      (eq : ∀i∈S,x.getD i false=y.getD i false) : C.eval x=C.eval y :=
    raw x y hx hy eq C.output (by simp)
  have full:=graph_reads C leg lev hk (kw.trans wm) mp S ctrl
  let U : Finset (Fin P):=Finset.univ.filter (fun i=>row m+i.val∉S)
  have ign : Ignores (m:=m) C U := by
    intro x a b ab
    apply ctrl _ _ (by simp) (by simp)
    intro i ins
    by_cases old:i<row m
    · simp [List.getD_eq_getElem?_getD,List.getElem?_append,old]
    · by_cases inside:i-row m<P
      · have eq:=ab ⟨i-row m,inside⟩ (by
          have split : row m+(i-row m)=i:=by omega
          simpa [U,split] using ins)
        simpa [List.getD_eq_getElem?_getD,List.getElem?_append,old,inside] using eq
      · simp [List.getD_eq_getElem?_getD,List.getElem?_append,old,inside]
  have short : U.card<row w := by
    by_contra no
    obtain ⟨D,hm,ds,all⟩:=exact_of_unread wm mp hk C leg lev U ign (by omega)
    have:=floor D hm all
    omega
  let E : Fin P ↪ ℕ := ⟨fun i=>row m+i.val,fun a b e=>Fin.ext (Nat.add_left_cancel e)⟩
  let R : Finset ℕ :=(Finset.univ \ U).map E
  have cnt : R.card = P-U.card := by
    simp [R,Finset.card_sdiff_of_subset (Finset.subset_univ U)]
  have rr : R⊆S := by
    intro j mem
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp mem
    have out: i∉U := (Finset.mem_sdiff.mp hi).2
    change row m+i.val∈S
    simpa [U] using out
  have dis : Disjoint (Finset.range (row m)) R := by
    apply Finset.disjoint_left.mpr
    intro i less got
    obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp got
    have cut := Finset.mem_range.mp less
    change row m+j.val<row m at cut
    omega
  have total:=Finset.card_le_card (Finset.union_subset full rr)
  rw [Finset.card_union_of_disjoint dis,Finset.card_range,cnt] at total
  have cs : S.card≤1+C.size := by simpa [Circuit.size] using sz
  omega

end PEqualNP.Outside.L_meta_171437_aux.Pad

namespace PEqualNP.Outside.L_meta_171437_aux.Pad
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_171437_aux.Graph
abbrev Answer (w k : ℕ) (x : List Bool) : Bool :=
  decide (∃K : Finset (Fin w), K.card=k ∧ ∀i∈K,∀j∈K,(i:ℕ)<j →
    x.getD (j.val*(j.val-1)/2+i.val) false=true)

theorem posted_region {m w k P : ℕ} (wm : w≤m) (kw : k≤w) (mp : row m≤P) (hk : 2≤k)
    (C : Circuit) (leg : Monotone2 C)
    (lev : ∀x : Fin (row m)→Bool,∀y : Fin P→Bool, (List.ofFn x++List.ofFn y).count true=row m →
      C.eval (List.ofFn x++List.ofFn y)=Answer m k (List.ofFn x))
    (floor : ∀D : Circuit,Monotone2 D→(∀z : Fin (row w)→Bool,
      D.eval (List.ofFn z)=Answer w k (List.ofFn z))→C.size+3≤D.size)
    (region : P≤row m+row w) : 2*(P-row w)≤C.size := by
  have read:=read_floor wm kw mp hk C leg (fun x y n=>by
    rw [lev x y n]
    exact (decide_eq_true_iff).trans (clique_iff x).symm) (fun D pos val=>by
      apply floor D pos
      intro z
      have yes := (val z).trans (clique_iff z)
      cases e:D.eval (List.ofFn z) <;> simp_all [Answer])
  omega
end PEqualNP.Outside.L_meta_171437_aux.Pad
