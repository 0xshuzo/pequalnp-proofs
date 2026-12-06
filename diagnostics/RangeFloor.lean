import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_465_aux.Touch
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

theorem touching {v k : ℕ} (hk : 2≤k) (kv : k≤v) (d : Fin (row v)) :
    ∃ x y : Fin (row v)→Bool,Clique v k x ∧ Colorable (k-1) y ∧ ∀p,p≠d → x p=y p := by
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
  refine ⟨x,y,clique,?_,fun w h=>by simp [y,h]⟩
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

theorem every_edge {v k : ℕ} (hk : 2≤k) (kv : k≤v) (C : Circuit) (leg : FanInTwo C)
    (yes : ∀x,Clique v k x → C.eval (List.ofFn x)=true)
    (no : ∀y : Fin (row v)→Bool,Colorable (n:=v) (k-1) y → C.eval (List.ofFn y)=false) : row v≤C.size+1 := by
  classical
  obtain ⟨S,sz,controls⟩:=RepReads.needed (row v) C.gates (fun g hg=>(leg g hg).2) {C.output}
  have all : Finset.range (row v)⊆S := by
    rintro i mem
    have less:=Finset.mem_range.mp mem
    by_contra miss
    obtain ⟨x,y,hx,hy,agree⟩:=touching hk kv ⟨i,less⟩
    have eq := controls (List.ofFn x) (List.ofFn y) (by simp) (by simp) (fun z hz=>by
      by_cases inRange : z<row v
      · have rel:=agree ⟨z,inRange⟩ (by
          intro e
          have same : z=i := congrArg Fin.val e
          exact miss (same ▸ hz))
        simpa [List.getD_eq_getElem?_getD,inRange] using rel
      · simp [List.getD_eq_getElem?_getD,inRange]) C.output (by simp)
    change C.eval (List.ofFn x)=C.eval (List.ofFn y) at eq
    simp [yes x hx,no y hy] at eq
  have bound:=Finset.card_le_card all
  simpa [Circuit.size,Nat.add_comm] using (by
    have s : S.card≤1+C.gates.length:=by simpa using sz
    simpa using bound.trans s : row v≤1+C.gates.length)

end PEqualNP.Outside.L_clb_465_aux.Touch

namespace PEqualNP.Outside.L_clb_465_aux.Touch

theorem moderate {a q d l : ℕ} (ha : 2*a≤q) (hd : 0<d) (hl : 0<l) (cap : l≤2*d) :
    a^l ≤ row (q^d) := by
  by_cases pos : a=0
  · simp [pos,Nat.zero_pow (show l≠0 by omega)]
  have qlarge : a≤q := by omega
  obtain ⟨e,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  let u:=a^(e+1)
  let n:=q^(e+1)
  have scale : 2*u≤n := by
    dsimp [u,n]
    rw [pow_succ,pow_succ,show 2*(a^e*a)=(2*a)*a^e by ring,mul_comm (q^e) q]
    exact Nat.mul_le_mul ha (Nat.pow_le_pow_left qlarge e)
  have power : a^l≤u*u := by
    have lim:=Nat.pow_le_pow_right (by omega : 0<a) cap
    simpa [u,two_mul,pow_add] using lim
  have upos : 0<u := Nat.pow_pos (by omega) _
  have below : u≤n-1 := by omega
  have large : 2*(u*u)≤n*(n-1) := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul scale below
  change a^l≤n*(n-1)/2
  omega

theorem subfloor {q D d l : ℕ} (base : 2≤D) (hd : 0<d) (hl : 0<l) (cap : l≤2*d) :
    (q/D)^l≤row (q^d) := by
  apply moderate _ hd hl cap
  calc 2*(q/D) ≤ D*(q/D) := Nat.mul_le_mul_right _ base
       _ ≤ q := by simpa [Nat.mul_comm] using Nat.div_mul_le_self q D

end PEqualNP.Outside.L_clb_465_aux.Touch

namespace PEqualNP.Outside.L_clb_465_aux.Touch
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The moderate-exponent range uses the same physical circuit as the submitted statement. -/
theorem range_floor {q D d l k : ℕ} (hk : 2≤k) (kv : k≤q^d) (base : 2≤D)
    (hd : 0<d) (hl : 0<l) (cap : l≤2*d) (C : Circuit) (legal : FanInTwo C)
    (yes : ∀x,Clique (q^d) k x → C.eval (List.ofFn x)=true)
    (no : ∀x : Fin (row (q^d))→Bool,Colorable (n:=q^d) (k-1) x → C.eval (List.ofFn x)=false) :
    (q/D)^l≤C.size+1 :=
  (subfloor base hd hl cap).trans (every_edge hk kv C legal yes no)

end PEqualNP.Outside.L_clb_465_aux.Touch
