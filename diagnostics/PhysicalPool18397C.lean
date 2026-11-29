import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18397
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def Hit (E : Finset (α × β)) (X : Finset α) (Y : Finset β) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, (x,y) ∈ E

def linear (U : Finset α) (V : Finset β) (X : Finset α) (Y : Finset β) : Prop :=
  (∃ x ∈ X, x ∈ U) ∨ (∃ y ∈ Y, y ∈ V)

structure PoleCover (E : Finset (α × β)) (p : α) (l : β) (U : Finset α) (V : Finset β) : Prop where
  hole : (p,l) ∉ E
  cover : ∀ x y, (x,y)∈E → x∈U ∨ y∈V
  left : ∀ x∈U, (x,l)∈E
  right : ∀ y∈V, (p,y)∈E

theorem guardedHole (E : Finset (α × β)) (U : Finset α) (V : Finset β)
    (H : Finset α → Finset β → Prop)
    (mono : ∀ X Y X' Y', X ⊆ X' → Y ⊆ Y' → H X Y → H X' Y')
    (correct : ∀ X Y, Hit E X Y ↔ H X Y ∧ linear U V X Y)
    (p : α) (l : β) (bad : H {p} {l}) (hole : (p,l)∉E) : PoleCover E p l U V := by
  classical
  refine ⟨hole,?_,?_,?_⟩
  · intro x y xy
    have out := ((correct {x} {y}).mp ⟨x,by simp,y,by simp,xy⟩).2
    simpa [linear] using out
  · intro x hx
    have out := (correct {p,x} {l}).mpr ⟨mono {p} {l} _ _ (by simp) (by simp) bad, Or.inl ⟨x,by simp,hx⟩⟩
    simpa [Hit,hole] using out
  · intro y hy
    have out := (correct {p} {l,y}).mpr ⟨mono {p} {l} _ _ (by simp) (by simp) bad, Or.inr ⟨y,by simp,hy⟩⟩
    simpa [Hit,hole] using out

def SquareFree (E : Finset (α × β)) : Prop :=
  ∀ p q l k, p≠q → l≠k → ¬((p,l)∈E ∧ (p,k)∈E ∧ (q,l)∈E ∧ (q,k)∈E)

def BothTwo (F : Finset (α × β)) : Prop :=
  ∀ a b, (a,b)∈F → (∃ c, c≠b ∧ (a,c)∈F) ∧ ∃ d, d≠a ∧ (d,b)∈F

structure ThetaCore (F : Finset (α × β)) (p : α) (l : β) (M : Finset (α × β)) : Prop where
  away : ∀ e∈M, e.1≠p ∧ e.2≠l
  row : Set.InjOn Prod.fst (M : Set (α × β))
  col : Set.InjOn Prod.snd (M : Set (α × β))
  exactly : ∀ a b, (a,b)∈F ↔ ∃ e∈M, (a=p ∧ b=e.2) ∨ (a=e.1 ∧ b=e.2) ∨ (a=e.1 ∧ b=l)

theorem guardedCore {E F : Finset (α × β)} {p : α} {l : β} {U : Finset α} {V : Finset β}
    (pc : PoleCover E p l U V) (sq : SquareFree E) (sub : F⊆E) (live : BothTwo F) :
    ∃ M, ThetaCore F p l M := by
  classical
  let M := F.filter fun e => e.1≠p ∧ e.2≠l
  have auniq (a : α) (b c : β) (ap : a≠p) (ab : (a,b)∈F) (ac : (a,c)∈F)
      (vb : b∈V) (vc : c∈V) : b=c := by
    by_contra ne
    exact sq a p b c ap ne ⟨sub ab,sub ac,pc.right b vb,pc.right c vc⟩
  have buniq (a d : α) (b : β) (bl : b≠l) (ab : (a,b)∈F) (db : (d,b)∈F)
      (ua : a∈U) (ud : d∈U) : a=d := by
    by_contra ne
    exact sq a d b l ne bl ⟨sub ab,pc.left a ua,sub db,pc.left d ud⟩
  have rowU {a : α} {b : β} (ab : (a,b)∈F) (ap : a≠p) : a∈U := by
    by_contra au
    obtain ⟨c,ne,ac⟩ := (live a b ab).1
    exact ne (auniq a c b ap ac ab ((pc.cover a c (sub ac)).resolve_left au)
      ((pc.cover a b (sub ab)).resolve_left au))
  have colV {a : α} {b : β} (ab : (a,b)∈F) (bl : b≠l) : b∈V := by
    by_contra bv
    obtain ⟨d,ne,db⟩ := (live a b ab).2
    exact ne (buniq d a b bl db ab ((pc.cover d b (sub db)).resolve_right bv)
      ((pc.cover a b (sub ab)).resolve_right bv))
  have rays {a : α} {b : β} (ab : (a,b)∈M) : (p,b)∈F ∧ (a,l)∈F := by
    obtain ⟨f,ap,bl⟩ := Finset.mem_filter.mp ab
    obtain ⟨⟨c,cb,ac⟩,⟨d,da,db⟩⟩ := live a b f
    have dp : d=p := by
      by_contra dn
      exact da (buniq d a b bl db f (rowU db dn) (rowU f ap))
    have cl : c=l := by
      by_contra cn
      exact cb (auniq a c b ap ac f (colV ac cn) (colV f bl))
    exact ⟨dp ▸ db, cl ▸ ac⟩
  refine ⟨M,fun e he => (Finset.mem_filter.mp he).2,?_,?_,?_⟩
  · rintro ⟨a,b⟩ he ⟨d,c⟩ hf eq
    change a=d at eq
    subst d
    obtain ⟨ab,ap,bl⟩ := Finset.mem_filter.mp he
    obtain ⟨ac,_,cl⟩ := Finset.mem_filter.mp hf
    exact Prod.ext rfl (auniq a b c ap ab ac (colV ab bl) (colV ac cl))
  · rintro ⟨a,b⟩ he ⟨d,c⟩ hf eq
    change b=c at eq
    subst c
    obtain ⟨ab,ap,bl⟩ := Finset.mem_filter.mp he
    obtain ⟨db,dp,_⟩ := Finset.mem_filter.mp hf
    exact Prod.ext (buniq a d b bl ab db (rowU ab ap) (rowU db dp)) rfl
  · intro a b
    constructor
    · intro ab
      by_cases ap : a=p
      · subst a
        have bl : b≠l := fun eq => pc.hole (eq ▸ sub ab)
        obtain ⟨d,dp,db⟩ := (live p b ab).2
        exact ⟨(d,b),Finset.mem_filter.mpr ⟨db,dp,bl⟩,Or.inl ⟨rfl,rfl⟩⟩
      · by_cases bl : b=l
        · subst b
          obtain ⟨c,cl,ac⟩ := (live a l ab).1
          exact ⟨(a,c),Finset.mem_filter.mpr ⟨ac,ap,cl⟩,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
        · exact ⟨(a,b),Finset.mem_filter.mpr ⟨ab,ap,bl⟩,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · rintro ⟨⟨d,c⟩,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact (rays he).1
      · exact (Finset.mem_filter.mp he).1
      · exact (rays he).2

end PEqualNP.Outside.L_meta_18397

namespace PEqualNP.Outside.L_meta_18397
namespace Physical
open PEqualNP.CircuitLowerBounds
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

lemma wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

lemma wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) := by
  simp [wiresFrom, List.foldl_append]

lemma wiresFrom_ext (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    let v := g.op.eval (g.inputs.map fun i => w.getD i false)
    obtain ⟨t, ht, hl⟩ := ih (w ++ [v])
    refine ⟨v :: t, ?_, by simp [hl]⟩
    have hstep : wiresFrom (g :: gs) w = wiresFrom gs (w ++ [v]) := rfl
    rw [hstep, ht]
    simp

lemma length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_ext gs w
  rw [ht, List.length_append, hl]

lemma getD_wiresFrom_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_ext gs w
  rw [ht, List.getD_append _ _ _ _ h]

lemma getD_wiresFrom_take (gs : List Gate) (w : List Bool) (k i : ℕ) (hk : k ≤ gs.length) :
    (wiresFrom (gs.take k) w).getD i false =
      if i < w.length + k then (wiresFrom gs w).getD i false else false := by
  have hlen : (wiresFrom (gs.take k) w).length = w.length + k := by
    rw [length_wiresFrom, List.length_take, min_eq_left hk]
  split_ifs with hi
  · have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
    conv_rhs => rw [hsplit, wiresFrom_append]
    exact (getD_wiresFrom_lt (gs.drop k) (wiresFrom (gs.take k) w) i (by omega)).symm
  · rw [List.getD_eq_default]
    omega

lemma getD_snoc_eq (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp

lemma getD_wiresFrom_gate (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k < gs.length) :
    (wiresFrom gs w).getD (w.length + k) false =
      (gs[k]).op.eval ((gs[k]).inputs.map fun i =>
        if i < w.length + k then (wiresFrom gs w).getD i false else false) := by
  have hsplit : gs = gs.take k ++ gs[k] :: gs.drop (k + 1) := by
    have h1 := (List.take_append_drop k gs).symm
    rw [List.drop_eq_getElem_cons hk] at h1
    exact h1
  have hlen : (wiresFrom (gs.take k) w).length = w.length + k := by
    rw [length_wiresFrom, List.length_take, min_eq_left (Nat.le_of_lt hk)]
  have heq : wiresFrom gs w =
      wiresFrom (gs.drop (k + 1))
        (wiresFrom (gs.take k) w ++
          [(gs[k]).op.eval ((gs[k]).inputs.map fun i => (wiresFrom (gs.take k) w).getD i false)]) := by
    conv_lhs => rw [hsplit, wiresFrom_append]
    rfl
  rw [heq, getD_wiresFrom_lt]
  · conv_lhs => rw [← hlen, getD_snoc_eq]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [getD_wiresFrom_take gs w k i (Nat.le_of_lt hk), heq]
  · rw [List.length_append, hlen]; simp

lemma gateOp_eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (l₁ l₂ : List Bool) (hlen : l₁.length = l₂.length)
    (hle : ∀ i, l₁.getD i false = true → l₂.getD i false = true) :
    op.eval l₁ = true → op.eval l₂ = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, id_eq]
    intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have h1 : l₁.getD i false = true := by
      have hi1 : i < l₁.length := by omega
      rw [List.getD_eq_getElem _ _ hi1]
      exact h _ (List.getElem_mem hi1)
    have h2 := hle i h1
    rwa [List.getD_eq_getElem _ _ hi] at h2
  · simp only [GateOp.eval, List.any_eq_true, id_eq]
    rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hb
    have h1 : l₁.getD i false = true := by
      rw [List.getD_eq_getElem _ _ hi]; exact hbi
    have h2 := hle i h1
    have hi2 : i < l₂.length := by omega
    rw [List.getD_eq_getElem _ _ hi2] at h2
    exact ⟨l₂[i], List.getElem_mem hi2, h2⟩

lemma wiresFrom_mono (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ (w₁ w₂ : List Bool), w₁.length = w₂.length →
      (∀ i, w₁.getD i false = true → w₂.getD i false = true) →
      ∀ i, (wiresFrom gs w₁).getD i false = true → (wiresFrom gs w₂).getD i false = true := by
  induction gs with
  | nil =>
    intro w₁ w₂ _ hle i hi
    exact hle i hi
  | cons g gs ih =>
    intro w₁ w₂ hlen hle i hi
    have hstep1 : wiresFrom (g :: gs) w₁ =
        wiresFrom gs (w₁ ++ [g.op.eval (g.inputs.map fun j => w₁.getD j false)]) := rfl
    have hstep2 : wiresFrom (g :: gs) w₂ =
        wiresFrom gs (w₂ ++ [g.op.eval (g.inputs.map fun j => w₂.getD j false)]) := rfl
    rw [hstep1] at hi
    rw [hstep2]
    apply ih (fun g' hg' => hmono g' (List.mem_cons_of_mem g hg')) _ _ (by simp [hlen]) _ i hi
    intro j hj
    by_cases hlt : j < w₁.length
    · rw [List.getD_append _ _ _ _ hlt] at hj
      rw [List.getD_append _ _ _ _ (by omega)]
      exact hle j hj
    · by_cases heq : j = w₁.length
      · subst heq
        rw [getD_snoc_eq] at hj
        rw [hlen, getD_snoc_eq]
        exact gateOp_eval_mono g.op (hmono g List.mem_cons_self)
          (g.inputs.map fun k => w₁.getD k false) (g.inputs.map fun k => w₂.getD k false)
          (by simp) (by
            intro t ht
            by_cases ht_lt : t < g.inputs.length
            · rw [List.getD_eq_getElem _ _ (by simpa using ht_lt)] at ht
              rw [List.getD_eq_getElem _ _ (by simpa using ht_lt)]
              simp only [List.getElem_map] at ht ⊢
              exact hle _ ht
            · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt ht_lt)] at ht
              exact Bool.noConfusion ht) hj
      · rw [List.getD_eq_default _ _ (by simp; omega)] at hj
        exact Bool.noConfusion hj

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
variable {n m : Nat}

def encoded (X : Finset (Fin n)) (Y : Finset (Fin m)) : Fin (n+m) → Bool :=
  Fin.addCases (fun a => decide (a∈X)) (fun b => decide (b∈Y))

def signal (C : Circuit) (i : Nat) (X : Finset (Fin n)) (Y : Finset (Fin m)) : Bool :=
  (wiresFrom C.gates (List.ofFn (encoded X Y))).getD i false

theorem signal_mono (C : Circuit) (ao : IsAO2 (n+m) C) (i : Nat)
    (X X' : Finset (Fin n)) (Y Y' : Finset (Fin m)) (xs : X⊆X') (ys : Y⊆Y') :
    signal C i X Y=true → signal C i X' Y'=true := by
  apply wiresFrom_mono C.gates (fun g hg => ao.1 g hg) _ _ (by simp)
  intro j hj
  by_cases hjlt : j < n+m
  · rw [List.getD_eq_getElem _ _ (by simpa using hjlt)] at hj ⊢
    simp only [List.getElem_ofFn] at hj ⊢
    have inc : ∀ t : Fin (n+m), encoded X Y t=true → encoded X' Y' t=true := by
      intro t
      cases t using Fin.addCases <;> simp only [encoded, Fin.addCases_left,Fin.addCases_right,decide_eq_true_eq]
      · exact fun h => xs h
      · exact fun h => ys h
    exact inc _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hj
    exact Bool.noConfusion hj

theorem rootDecomposition (C : Circuit) (t i j : Nat) (ht : t<C.gates.length)
    (root : C.output = n+m+t) (op : C.gates[t].op=.and) (args : C.gates[t].inputs=[i,j])
    (hi : i<n+m+t) (hj : j<n+m+t) (X : Finset (Fin n)) (Y : Finset (Fin m)) :
    circuitFun (n+m) C (encoded X Y) = (signal C i X Y && signal C j X Y) := by
  let w := List.ofFn (encoded X Y)
  have hw : w.length=n+m := by simp [w]
  have gate := getD_wiresFrom_gate C.gates w t ht
  rw [hw,op,args] at gate
  change (wiresFrom C.gates w).getD C.output false = _
  rw [root,gate]
  simp [signal,w,GateOp.eval,hi,hj]

theorem physicalGuard (E : Finset (Fin n × Fin m)) (U : Finset (Fin n)) (V : Finset (Fin m))
    (C : Circuit) (ao : IsAO2 (n+m) C) (t i j : Nat) (ht : t<C.gates.length)
    (root : C.output=n+m+t) (op : C.gates[t].op=.and) (args : C.gates[t].inputs=[i,j])
    (hi : i<n+m+t) (hj : j<n+m+t)
    (guard : ∀ X Y, signal C j X Y = true ↔ linear U V X Y)
    (correct : ∀ x, circuitFun (n+m) C x = decide
      (∃ a b, (a,b)∈E ∧ x (Fin.castAdd m a)=true ∧ x (Fin.natAdd n b)=true))
    (p : Fin n) (l : Fin m) (bad : signal C i {p} {l}=true) (hole : (p,l)∉E) :
    PoleCover E p l U V := by
  apply guardedHole E U V (fun X Y => signal C i X Y=true) _ _ p l bad hole
  · intro X Y X' Y' xs ys
    exact signal_mono C ao i X X' Y Y' xs ys
  · intro X Y
    have eq := (correct (encoded X Y)).symm.trans (rootDecomposition C t i j ht root op args hi hj X Y)
    have iff := Bool.eq_iff_iff.mp eq
    simp only [encoded,Fin.addCases_left,Fin.addCases_right, decide_eq_true_eq,Bool.and_eq_true] at iff
    rw [←guard X Y]
    exact (show Hit E X Y ↔ ∃ a b, (a,b)∈E ∧ a∈X ∧ b∈Y from
      ⟨fun ⟨a,ha,b,hb,h⟩ => ⟨a,b,h,ha,hb⟩,fun ⟨a,b,h,ha,hb⟩ => ⟨a,ha,b,hb,h⟩⟩).trans iff

end Physical
end PEqualNP.Outside.L_meta_18397
namespace PEqualNP.Outside.L_meta_18397.Pool
inductive Source (α β : Type) where
  | row : α → Source α β
  | col : β → Source α β
  | group : Finset β → Source α β
  deriving DecidableEq

variable {α β : Type} [DecidableEq α] [DecidableEq β]
def get (X : Finset α) (Y : Finset β) : Source α β → Bool
  | .row a => decide (a∈X)
  | .col b => decide (b∈Y)
  | .group V => decide (∃ b∈V, b∈Y)

def hit (E : Finset (α × β)) (X : Finset α) (Y : Finset β) :=
  ∃ p∈X, ∃ l∈Y, (p,l)∈E

def subsetRow (E : Finset (α × β)) (p : α) (V : Finset β) := ∀ b∈V, (p,b)∈E

theorem distinguishColumn [Fintype β] (E : Finset (α × β)) (p : α) (l : β)
    (t : Source α β) (groups : ∀ V, t=.group V → 2≤V.card → ¬subsetRow E p V)
    (yes : get {p} {l} t=true)
    (no : get {p} (Finset.univ.filter (fun b => (p,b)∉E)) t=false) :
    t=.col l ∨ t=.group {l} := by
  cases t with
  | row a =>
    change decide (a∈({p}:Finset α))=true at yes
    change decide (a∈({p}:Finset α))=false at no
    simp_all
  | col b =>
    have e : b=l := by simpa [get] using yes
    exact Or.inl (congrArg Source.col e)
  | group V =>
    have vl : l∈V := by simpa [get] using yes
    have sub : subsetRow E p V := by
      intro b bv
      by_contra h
      have t : get {p} (Finset.univ.filter (fun c => (p,c)∉E)) (.group V)=true :=
        decide_eq_true (show ∃ c∈V,c∈Finset.univ.filter (fun d => (p,d)∉E) from
          ⟨b,bv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
      rw [t] at no
      contradiction
    have card : V.card≤1 := by
      by_contra nc
      exact groups V rfl (by omega) sub
    have eq : V={l} := by
      ext b
      constructor
      · intro bv
        exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp card) b bv l vl)
      · simp only [Finset.mem_singleton]
        rintro rfl
        exact vl
    exact Or.inr (congrArg Source.group eq)

theorem otherRow (E : Finset (α × β))
    (sq : ∀ p q l k, p≠q → l≠k → ¬((p,l)∈E ∧ (p,k)∈E ∧ (q,l)∈E ∧ (q,k)∈E))
    (p q : α) (ne : p ≠ q) (V : Finset β) (two : 2≤V.card) (rowq : subsetRow E q V) :
    ¬subsetRow E p V := by
  intro rowp
  obtain ⟨l,hl,k,hk,lk⟩ := Finset.one_lt_card.mp (show 1<V.card by omega)
  exact sq p q l k ne lk ⟨rowp l hl,rowp k hk,rowq l hl,rowq k hk⟩

variable {N : Nat}
def encoded (T : Fin N → Source α β) (X : Finset α) (Y : Finset β) : Fin N → Bool :=
  fun i => get X Y (T i)
def respects (F : (Fin N → Bool) → Bool) (S : Finset (Fin N)) :=
  ∀ x y, (∀ i∈S, x i=true → y i=true) → F x=true → F y=true

theorem requiredCol [Fintype β] (E : Finset (α × β)) (T : Fin N → Source α β)
    (F : (Fin N → Bool) → Bool) (S : Finset (Fin N)) (resp : respects F S)
    (rep : ∀ X Y, F (encoded T X Y)=true ↔ hit E X Y) (p : α) (l : β) (edge : (p,l)∈E)
    (locality : ∀ i∈S, ∀ V, T i=.group V → 2≤V.card → ¬subsetRow E p V) :
    ∃ i∈S, T i=.col l ∨ T i=.group {l} := by
  classical
  let B := Finset.univ.filter (fun b => (p,b)∉E)
  have no : ¬hit E {p} B := by
    rintro ⟨a,ha,b,hb,ab⟩
    have e := Finset.mem_singleton.mp ha
    subst a
    exact (Finset.mem_filter.mp hb).2 ab
  have yes : hit E {p} {l} := ⟨p,by simp,l,by simp,edge⟩
  by_contra neg
  apply no
  apply (rep _ _).mp
  apply resp _ _ _ ((rep _ _).mpr yes)
  intro i hi positive
  cases h : get {p} B (T i) with
  | true => exact h
  | false =>
    exact False.elim (neg ⟨i,hi,distinguishColumn E p l (T i) (locality i hi) positive h⟩)

theorem requiredRow (E : Finset (α × β)) (T : Fin N → Source α β)
    (F : (Fin N → Bool) → Bool) (S : Finset (Fin N)) (resp : respects F S)
    (rep : ∀ X Y, F (encoded T X Y)=true ↔ hit E X Y) (p : α) (l : β) (edge : (p,l)∈E) :
    ∃ i∈S, T i=.row p := by
  classical
  by_contra neg
  have no : ¬hit E ∅ {l} := by simp [hit]
  apply no
  apply (rep _ _).mp
  apply resp (encoded T {p} {l}) (encoded T ∅ {l}) _ ((rep {p} {l}).mpr ⟨p,by simp,l,by simp,edge⟩)
  intro i hi v
  change get {p} {l} (T i)=true at v
  change get ∅ {l} (T i)=true
  cases t : T i with
  | row a =>
    have eq : a=p := by simpa [t,get] using v
    exact False.elim (neg ⟨i,hi,eq ▸ t⟩)
  | col b => simpa only [t,get] using v
  | group U => simpa only [t,get] using v

end PEqualNP.Outside.L_meta_18397.Pool
namespace PEqualNP.Outside.L_meta_18397.Pool
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.CleanedNonEdge Finset

private def evalFrom {α : Type} (d : α) (op : GateOp → List α → α) (gates : List Gate) (xs : List α) :
    List α :=
  gates.foldl (fun u g => u ++ [op g.op (g.inputs.map fun i => u.getD i d)]) xs

private lemma evalFrom_cons {α : Type} (d : α) (op : GateOp → List α → α) (g : Gate) (gs : List Gate)
    (xs : List α) :
    evalFrom d op (g :: gs) xs = evalFrom d op gs
      (xs ++ [op g.op (g.inputs.map fun i => xs.getD i d)]) := rfl

private lemma evalFrom_length {α : Type} (d : α) (op : GateOp → List α → α) (gs : List Gate)
    (xs : List α) : (evalFrom d op gs xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp [evalFrom]
  | cons g gs ih => rw [evalFrom_cons, ih]; simp; omega

private def run (gs : List Gate) (xs : List Bool) : List Bool :=
  evalFrom false GateOp.eval gs xs

private lemma run_snoc (gs : List Gate) (g : Gate) (xs : List Bool) :
    run (gs ++ [g]) xs = run gs xs ++ [g.op.eval (g.inputs.map fun i => (run gs xs).getD i false)] := by
  simp [run, evalFrom, List.foldl_append]

private lemma run_length (gs : List Gate) (xs : List Bool) :
    (run gs xs).length = xs.length + gs.length :=
  evalFrom_length false GateOp.eval gs xs

private lemma supports (n : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (F : Finset ℕ) :
    ∃ S : Finset ℕ, S.card ≤ F.card + gs.length ∧
      ∀ (x y : List Bool), x.length = n → y.length = n →
        (∀ i ∈ S, x.getD i false = y.getD i false) →
        ∀ i ∈ F, (run gs x).getD i false = (run gs y).getD i false := by
  induction gs using List.reverseRecOn generalizing F with
  | nil => exact ⟨F, by simp, fun _ _ _ _ ha => ha⟩
  | append_singleton gs g ih =>
    let j := n + gs.length
    let B := if j ∈ F then F.erase j ∪ g.inputs.toFinset else F
    have hb : B.card ≤ F.card + 1 := by
      by_cases hj : j ∈ F
      · have hu := Finset.card_union_le (F.erase j) g.inputs.toFinset
        have he := Finset.card_erase_add_one hj
        have hd := (List.toFinset_card_le g.inputs).trans (hg g (by simp))
        simp only [B, ite_eq_left hj]
        omega
      · simp [B, hj]
    obtain ⟨S, hS, hs⟩ := ih (fun a ha => hg a (List.mem_append_left _ ha)) B
    refine ⟨S, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    intro x y hx hy ha i hi
    have ex : (run gs x).length = j := by simp [run_length, hx, j]
    have ey : (run gs y).length = j := by simp [run_length, hy, j]
    rw [run_snoc, run_snoc]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
      apply hs x y hx hy ha i
      by_cases hj : j ∈ F
      · simpa [B, hj] using Finset.mem_union_left g.inputs.toFinset (Finset.mem_erase.mpr ⟨hij.ne, hi⟩)
      · simpa [B, hj] using hi
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      simp only [ex, ey, Nat.sub_self, List.getD_cons_zero]
      congr 1
      apply List.map_congr_left
      intro k hk
      apply hs x y hx hy ha k
      simpa [B, hi] using Finset.mem_union_right (F.erase j) (List.mem_toFinset.mpr hk)
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]


theorem physicalPorts (N : Nat) (C : Circuit) (ao : IsAO2 N C) :
    ∃ S : Finset (Fin N), S.card≤C.size+1 ∧ respects (circuitFun N C) S := by
  classical
  obtain ⟨Z,pay,basis⟩ := supports N C.gates (fun g hg => (ao.2.2 g hg).le) {C.output}
  let S := Finset.univ.filter (fun i : Fin N => i.val∈Z)
  have inc : S.image Fin.val ⊆ Z := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hi).2
  have count := Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ Fin.val_injective] at count
  refine ⟨S,?_,?_⟩
  · simpa only [Finset.card_singleton,Nat.add_comm 1,Circuit.size] using count.trans pay
  · intro x y agree yes
    let z : Fin N → Bool := fun i => x i && y i
    have eq : circuitFun N C x = circuitFun N C z := by
      apply basis (List.ofFn x) (List.ofFn z) (by simp) (by simp) _ C.output (by simp)
      intro j hj
      by_cases lt : j<N
      · rw [List.getD_eq_getElem _ _ (by simpa using lt),List.getD_eq_getElem _ _ (by simpa using lt)]
        simp only [List.getElem_ofFn]
        let i : Fin N := ⟨j,lt⟩
        have si : i∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
        change x i = (x i && y i)
        cases h : x i with
        | false => rfl
        | true => simp [agree i si h]
      · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt lt),List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt lt)]
    have mono := Physical.wiresFrom_mono C.gates (fun g hg => ao.1 g hg)
      (List.ofFn z) (List.ofFn y) (by simp)
    have yesZ : circuitFun N C z = true := eq.symm.trans yes
    apply mono _ C.output yesZ
    intro j hj
    by_cases lt : j<N
    · rw [List.getD_eq_getElem _ _ (by simpa using lt)] at hj ⊢
      simp only [List.getElem_ofFn] at hj ⊢
      exact (Bool.and_eq_true_iff.mp hj).2
    · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt lt)] at hj
      contradiction

variable {N : Nat} {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype β]
def need (A : Finset α) (B : Finset β) : Finset (Source α β) :=
  A.image Source.row ∪ B.image Source.col

theorem numNeed (A : Finset α) (B : Finset β) : (need A B).card=A.card+B.card := by
  classical
  unfold need
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ e => Source.row.inj e),Finset.card_image_of_injective _ (fun _ _ e => Source.col.inj e)]
  · apply Finset.disjoint_left.mpr
    intro t ta tb
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ta
    obtain ⟨l,_,eq⟩ := Finset.mem_image.mp tb
    cases eq

theorem literalPorts (E : Finset (α × β)) (A : Finset α) (B : Finset β) (T : Fin N → Source α β)
    (F : (Fin N → Bool) → Bool) (S : Finset (Fin N)) (resp : respects F S)
    (rep : ∀ X Y, F (encoded T X Y)=true ↔ hit E X Y)
    (actA : ∀ a∈A, ∃ b, (a,b)∈E)
    (actB : ∀ b∈B, ∃ a, (a,b)∈E ∧ ∀ i∈S, ∀ V, T i=.group V → 2≤V.card → ¬subsetRow E a V)
    (large : ∀ i V, T i=.group V → 2≤V.card) : need A B ⊆ S.image T := by
  classical
  intro t ht
  rcases Finset.mem_union.mp ht with left|right
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp left
    obtain ⟨l,pl⟩ := actA p hp
    obtain ⟨i,hi,eq⟩ := requiredRow E T F S resp rep p l pl
    exact Finset.mem_image.mpr ⟨i,hi,eq⟩
  · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp right
    obtain ⟨p,pl,loc⟩ := actB l hl
    obtain ⟨i,hi,eq|eq⟩ := requiredCol E T F S resp rep p l pl loc
    · exact Finset.mem_image.mpr ⟨i,hi,eq⟩
    · have nc := large i {l} eq
      simp at nc

end PEqualNP.Outside.L_meta_18397.Pool
namespace PEqualNP.Outside.L_meta_18397.Pool
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
variable {N : Nat} {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype β]

def withHelp (T : Fin N → Source α β) (X : Finset α) (Y : Finset β) (h : Fin N → Bool) :=
  fun i => match T i with
    | .group _ => h i
    | .row a => decide (a∈X)
    | .col b => decide (b∈Y)

theorem value_bare (T : Fin N → Source α β) (X : Finset α) (Y : Finset β) (h : Fin N → Bool)
    (i : Fin N) (raw : ∀ V, T i≠.group V) :
    encoded T X Y i = withHelp T X Y h i := by
  cases eq : T i with
  | row a => simp [encoded,get,withHelp,eq]
  | col a => simp [encoded,get,withHelp,eq]
  | group V => exact False.elim (raw V eq)

theorem noHelp (E : Finset (α × β)) (A : Finset α) (B : Finset β) (T : Fin N → Source α β)
    (C : Circuit) (ao : IsAO2 N C)
    (rep : ∀ X Y, circuitFun N C (encoded T X Y)=true ↔ hit E X Y)
    (actA : ∀ a∈A, ∃ b, (a,b)∈E)
    (actB : ∀ b∈B, ∃ a, (a,b)∈E ∧ ∀ i, ∀ V, T i=.group V → 2≤V.card → ¬subsetRow E a V)
    (large : ∀ i V, T i=.group V → 2≤V.card) :
    A.card+B.card ≤ C.size ∨
      ∀ X Y h, circuitFun N C (withHelp T X Y h)=true ↔ hit E X Y := by
  classical
  obtain ⟨S,pay,resp⟩ := physicalPorts N C ao
  have needS := literalPorts E A B T _ S resp rep actA (by
    intro b hb
    obtain ⟨a,ha,loc⟩ := actB b hb
    exact ⟨a,ha,fun i _ => loc i⟩) large
  by_cases hsize : A.card+B.card ≤ C.size
  · exact Or.inl hsize
  refine Or.inr ?_
  have price : (S.image T).card ≤ (need A B).card := by
    have hi : (S.image T).card ≤ S.card := Finset.card_image_le
    rw [numNeed]
    omega
  have eqs : need A B = S.image T := Finset.eq_of_subset_of_card_le needS price
  have absent (i) (hi : i∈S) (V) : T i ≠ .group V := by
    intro stored
    have mem : Source.group V ∈ need A B := by
      rw [eqs,←stored]
      exact Finset.mem_image_of_mem T hi
    rcases Finset.mem_union.mp mem with m|m <;>
      obtain ⟨z,_,bad⟩ := Finset.mem_image.mp m <;> cases bad
  intro X Y h
  have eq (i) (hi : i∈S) := value_bare T X Y h i (absent i hi)
  constructor
  · exact fun pos => (rep X Y).mp (resp _ _ (fun i hi t => (eq i hi).trans t) pos)
  · exact fun hit => resp _ _ (fun i hi t => (eq i hi).symm.trans t) ((rep X Y).mpr hit)

end PEqualNP.Outside.L_meta_18397.Pool
