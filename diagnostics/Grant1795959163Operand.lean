import Mathlib.Combinatorics.Hall.Basic
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17162.Ramsey
structure Word where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  deriving DecidableEq

def word (f : Fin 5 → Bool) : Word := ⟨f 0,f 1,f 2,f 3,f 4⟩
def atRow (w : Word) (i : Fin 5) : Bool := ![w.a,w.b,w.c,w.d,w.e] i
theorem readWord (f : Fin 5 → Bool) (i : Fin 5) : atRow (word f) i = f i := by
  fin_cases i <;> rfl

def words : List Word := [⟨false,false,false,false,false⟩,
  ⟨false,false,false,false,true⟩,
  ⟨false,false,false,true,false⟩,
  ⟨false,false,false,true,true⟩,
  ⟨false,false,true,false,false⟩,
  ⟨false,false,true,false,true⟩,
  ⟨false,false,true,true,false⟩,
  ⟨false,false,true,true,true⟩,
  ⟨false,true,false,false,false⟩,
  ⟨false,true,false,false,true⟩,
  ⟨false,true,false,true,false⟩,
  ⟨false,true,false,true,true⟩,
  ⟨false,true,true,false,false⟩,
  ⟨false,true,true,false,true⟩,
  ⟨false,true,true,true,false⟩,
  ⟨false,true,true,true,true⟩,
  ⟨true,false,false,false,false⟩,
  ⟨true,false,false,false,true⟩,
  ⟨true,false,false,true,false⟩,
  ⟨true,false,false,true,true⟩,
  ⟨true,false,true,false,false⟩,
  ⟨true,false,true,false,true⟩,
  ⟨true,false,true,true,false⟩,
  ⟨true,false,true,true,true⟩,
  ⟨true,true,false,false,false⟩,
  ⟨true,true,false,false,true⟩,
  ⟨true,true,false,true,false⟩,
  ⟨true,true,false,true,true⟩,
  ⟨true,true,true,false,false⟩,
  ⟨true,true,true,false,true⟩,
  ⟨true,true,true,true,false⟩,
  ⟨true,true,true,true,true⟩]

theorem covers (w : Word) : w∈words := by
  rcases w with ⟨a,b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

def pairs : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
theorem pairNe : ∀ x ∈ pairs, x.1 ≠ x.2 := by decide
def legal (u v : Word) : Bool := pairs.all fun p =>
  !(atRow u p.1 == atRow v p.1 && atRow u p.2 == atRow v p.2 && atRow u p.1 == atRow u p.2)

def search : Nat → List Word → Bool
  | 0, _ => true
  | k+1, ws => ws.any fun u => search k (ws.filter (legal u))

theorem complete {k : Nat} (ws : List Word) (f : Fin k → Word)
    (m : ∀ i, f i ∈ ws) (ok : ∀ i j, i ≠ j → legal (f i) (f j) = true) :
    search k ws = true := by
  induction k generalizing ws with
  | zero => rfl
  | succ k ih =>
    rw [search,List.any_eq_true]
    refine ⟨f 0,m 0,ih _ (fun i => f i.succ) ?_ ?_⟩
    · intro i
      exact List.mem_filter.mpr ⟨m i.succ,ok 0 i.succ (Fin.succ_ne_zero i).symm⟩
    · intro i j ne
      exact ok _ _ (fun h => ne (Fin.succ_injective _ h))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem noFive : search 5 words = false := by decide +kernel

theorem rectangle (F : Fin 5 → Fin 5 → Bool) :
    ∃ a b i j, a ≠ b ∧ i ≠ j ∧ F a i=F a j ∧ F b i=F b j ∧ F a i=F b i := by
  by_contra h
  let f (j : Fin 5) := word (fun a => F a j)
  have ok (i j : Fin 5) (ne : i ≠ j) : legal (f i) (f j) = true := by
    apply List.all_eq_true.mpr
    rintro ⟨a,b⟩ mem
    have notAll : ¬ (F a i=F a j ∧ F b i=F b j ∧ F a i=F b i) :=
      fun t => h ⟨a,b,i,j,pairNe _ mem,ne,t⟩
    change (!(atRow (f i) a == atRow (f j) a && atRow (f i) b == atRow (f j) b &&
        atRow (f i) a == atRow (f i) b)) = true
    simp only [f,readWord]
    have check : ∀ (u v w z : Bool), ¬(u=v ∧ w=z ∧ u=w) →
        (!(u == v && w == z && u == w)) = true := by decide
    exact check _ _ _ _ notAll
  have bad := complete words f (fun j => covers _) ok
  rw [noFive] at bad
  contradiction

end PEqualNP.Outside.L_meta_17162.Ramsey
namespace PEqualNP.Outside.L_meta_17162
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

end PEqualNP.Outside.L_meta_17162

namespace PEqualNP.Outside.L_meta_17162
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
end PEqualNP.Outside.L_meta_17162

namespace PEqualNP.Outside.L_meta_17162
private theorem saturate {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (r : α → β → Prop) (A : Finset α) (B : Finset β)
    (cov : ∀ a b, r a b → a ∈ A ∨ b ∈ B)
    (minimal : ∀ (X : Finset α) (Y : Finset β),
      (∀ a b, r a b → a ∈ X ∨ b ∈ Y) → A.card+B.card ≤ X.card+Y.card) :
    ∃ f : A → β, Function.Injective f ∧ ∀ a : A, r a (f a) ∧ f a ∉ B := by
  classical
  let adj (a : A) := Finset.univ.filter fun b => r a b ∧ b ∉ B
  have hall (s : Finset A) : s.card ≤ (s.biUnion adj).card := by
    let X : Finset α := s.map (Function.Embedding.subtype _)
    let Y := s.biUnion adj
    have Xsub : X ⊆ A := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
      exact i.property
    have replacement : ∀ a b, r a b → a ∈ A \ X ∨ b ∈ B ∪ Y := by
      intro a b h
      by_cases hb : b ∈ B
      · exact Or.inr (Finset.mem_union_left _ hb)
      have ha := (cov a b h).resolve_right hb
      by_cases hx : a ∈ X
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
        exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hb⟩⟩))
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨ha,hx⟩)
    have bound := minimal _ _ replacement
    have card := Finset.card_sdiff_add_card_eq_card Xsub
    have union := Finset.card_union_le B Y
    have sizeX : X.card = s.card := Finset.card_map _
    change s.card ≤ Y.card
    omega
  obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
  exact ⟨f,inj,fun a => (Finset.mem_filter.mp (mem a)).2⟩

theorem matchingCover (n m : ℕ) (E : Finset (Fin n × Fin m)) :
    ∃ (M : Finset (Fin n × Fin m)) (A : Finset (Fin n)) (B : Finset (Fin m)),
      M ⊆ E ∧ Set.InjOn Prod.fst (M : Set (Fin n × Fin m)) ∧
      Set.InjOn Prod.snd (M : Set (Fin n × Fin m)) ∧
      (∀ e ∈ E, e.1 ∈ A ∨ e.2 ∈ B) ∧ A.card+B.card ≤ M.card := by
  classical
  let cover (A : Finset (Fin n)) (B : Finset (Fin m)) :=
    ∀ a b, (a,b) ∈ E → a ∈ A ∨ b ∈ B
  have has : ∃ k, ∃ A B, cover A B ∧ A.card+B.card = k :=
    ⟨_,Finset.univ,∅,fun a _ _ => Or.inl (Finset.mem_univ a),rfl⟩
  obtain ⟨A,B,cov,least⟩ := Nat.find_spec has
  have minAB (X Y) (h : cover X Y) : A.card+B.card ≤ X.card+Y.card := by
    rw [least]
    exact Nat.find_min' has ⟨X,Y,h,rfl⟩
  obtain ⟨f,fi,hf⟩ := saturate (fun (a : Fin n) (b : Fin m) => (a,b) ∈ E) A B cov minAB
  obtain ⟨g,gi,hg⟩ := saturate (fun (b : Fin m) (a : Fin n) => (a,b) ∈ E) B A
    (fun b a h => (cov a b h).symm) (fun Y X h => by
      simpa only [Nat.add_comm] using minAB X Y (fun a b he => (h b a he).symm))
  let pair : A ⊕ B → Fin n × Fin m := Sum.elim (fun a => (a.val,f a)) (fun b => (g b,b.val))
  have first : Function.Injective (Prod.fst ∘ pair) := by
    intro i j eq
    cases i with
    | inl a =>
      cases j with
      | inl a' => exact congrArg Sum.inl (Subtype.ext eq)
      | inr b => exact False.elim ((hg b).2 ((show a.val = g b from eq) ▸ a.property))
    | inr b =>
      cases j with
      | inl a => exact False.elim ((hg b).2 ((show a.val = g b from eq.symm) ▸ a.property))
      | inr b' => exact congrArg Sum.inr (gi eq)
  have second : Function.Injective (Prod.snd ∘ pair) := by
    intro i j eq
    cases i with
    | inl a =>
      cases j with
      | inl a' => exact congrArg Sum.inl (fi eq)
      | inr b => exact False.elim ((hf a).2 ((show b.val = f a from eq.symm) ▸ b.property))
    | inr b =>
      cases j with
      | inl a => exact False.elim ((hf a).2 ((show b.val = f a from eq) ▸ b.property))
      | inr b' => exact congrArg Sum.inr (Subtype.ext eq)
  let M := Finset.univ.image pair
  refine ⟨M,A,B,?_,?_,?_,fun e he => cov _ _ he,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    cases i with
    | inl a => exact (hf a).1
    | inr b => exact (hg b).1
  · intro e he e' he' eq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he'
    exact congrArg pair (first eq)
  · intro e he e' he' eq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he'
    exact congrArg pair (second eq)
  · simp [M,Finset.card_image_of_injective _ (Function.Injective.of_comp first)]



end PEqualNP.Outside.L_meta_17162
namespace PEqualNP.Outside.L_meta_17162
variable {n m : Nat}

def BadFive (D : Finset (Fin n × Fin m)) : Prop :=
  ∃ (p : Fin 5 → Fin n) (l : Fin 5 → Fin m), Function.Injective p ∧ Function.Injective l ∧
    ∀ i, (p i,l i) ∈ D

theorem crossLimit (E A B : Finset (Fin n × Fin m)) (sq : SquareFree E)
    (cross : ∀ p l q k, (p,l) ∈ A → (q,k) ∈ B → (p,k) ∈ E ∨ (q,l) ∈ E) :
    ¬(BadFive A ∧ BadFive B) := by
  classical
  rintro ⟨⟨p,l,pi,li,hA⟩,⟨q,k,qi,ki,hB⟩⟩
  let f (i j : Fin 5) : Bool := decide ((p i,k j) ∈ E)
  obtain ⟨a,b,i,j,ab,ij,h1,h2,h3⟩ := Ramsey.rectangle f
  by_cases on : f a i = true
  · have eqs : f a j = true ∧ f b i = true ∧ f b j = true := ⟨h1.symm.trans on,h3.symm.trans on,(h3.trans h2).symm.trans on⟩
    exact sq _ _ _ _ (fun e => ab (pi e)) (fun e => ij (ki e)) ⟨of_decide_eq_true on,
      of_decide_eq_true eqs.1,of_decide_eq_true eqs.2.1,of_decide_eq_true eqs.2.2⟩
  · have off (s t : Fin 5) (h : f s t = f a i) : (q t,l s) ∈ E := by
      apply (cross _ _ _ _ (hA s) (hB t)).resolve_left
      intro hit
      exact on (h.symm.trans (show f s t=true from decide_eq_true hit))
    exact sq _ _ _ _ (fun e => ij (qi e)) (fun e => ab (li e)) ⟨off a i rfl,
      off b i h3.symm,off a j h1.symm,off b j (h3.trans h2).symm⟩

def dirty (E : Finset (Fin n × Fin m)) (H : Finset (Fin n) → Finset (Fin m) → Bool) :=
  Finset.univ.filter fun e : Fin n × Fin m => e ∉ E ∧ H {e.1} {e.2}=true

theorem dirtyCross (E : Finset (Fin n × Fin m))
    (H K : Finset (Fin n) → Finset (Fin m) → Bool)
    (hH : ∀ X X' Y Y', X⊆X' → Y⊆Y' → H X Y=true → H X' Y'=true)
    (hK : ∀ X X' Y Y', X⊆X' → Y⊆Y' → K X Y=true → K X' Y'=true)
    (sound : ∀ X Y, H X Y=true → K X Y=true → Hit E X Y) :
    ∀ p l q k, (p,l)∈dirty E H → (q,k)∈dirty E K → (p,k)∈E ∨ (q,l)∈E := by
  classical
  intro p l q k hp hq
  obtain ⟨bad1,yes1⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨bad2,yes2⟩ := (Finset.mem_filter.mp hq).2
  have e := sound {p,q} {l,k} (hH {p} _ {l} _ (by simp) (by simp) yes1)
    (hK {q} _ {k} _ (by simp) (by simp) yes2)
  rcases e with ⟨x,hx,y,hy,hit⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | exact Or.inl hit | exact Or.inr hit | contradiction

theorem bigMatching {D M : Finset (Fin n × Fin m)} (sub : M⊆D)
    (fst : Set.InjOn Prod.fst (M : Set (Fin n × Fin m)))
    (snd : Set.InjOn Prod.snd (M : Set (Fin n × Fin m))) (big : 5 ≤ M.card) : BadFive D := by
  classical
  let ix : Fin 5 ↪ Fin M.card := ⟨fun i => ⟨i.val,lt_of_lt_of_le i.isLt big⟩,fun _ _ h => Fin.ext (congrArg (fun z : Fin M.card => z.val) h)⟩
  let eqv : M ≃ Fin M.card := Fintype.equivFinOfCardEq (by simp)
  let take (i : Fin 5) : M := eqv.symm (ix i)
  have tinj : Function.Injective take := eqv.symm.injective.comp ix.injective
  refine ⟨fun i => (take i).val.1,fun i => (take i).val.2,?_,?_,fun i => sub (take i).property⟩
  · intro i j h
    exact tinj (Subtype.ext (fst (take i).property (take j).property h))
  · intro i j h
    exact tinj (Subtype.ext (snd (take i).property (take j).property h))

def FourCover (D : Finset (Fin n × Fin m)) : Prop :=
  ∃ (U : Finset (Fin n)) (V : Finset (Fin m)), U.card+V.card ≤ 4 ∧ ∀ e ∈ D, e.1 ∈ U ∨ e.2 ∈ V

theorem cheapOfNoFive (D : Finset (Fin n × Fin m)) (h : ¬ BadFive D) : FourCover D := by
  obtain ⟨M,U,V,sub,fi,si,cov,price⟩ := matchingCover n m D
  refine ⟨U,V,?_,cov⟩
  by_contra big
  exact h (bigMatching sub fi si (by omega))

theorem oneCheap (E : Finset (Fin n × Fin m)) (sq : SquareFree E)
    (H K : Finset (Fin n) → Finset (Fin m) → Bool)
    (hH : ∀ X X' Y Y', X⊆X' → Y⊆Y' → H X Y=true → H X' Y'=true)
    (hK : ∀ X X' Y Y', X⊆X' → Y⊆Y' → K X Y=true → K X' Y'=true)
    (sound : ∀ X Y, H X Y=true → K X Y=true → Hit E X Y) :
    FourCover (dirty E H) ∨ FourCover (dirty E K) := by
  classical
  have lim := crossLimit E _ _ sq (dirtyCross E H K hH hK sound)
  by_cases a : BadFive (dirty E H)
  · exact Or.inr (cheapOfNoFive _ (fun b => lim ⟨a,b⟩))
  · exact Or.inl (cheapOfNoFive _ a)

end PEqualNP.Outside.L_meta_17162

namespace PEqualNP.Outside.L_meta_17162.Physical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
variable {n m : Nat}

theorem soundLimit (E : Finset (Fin n × Fin m)) (sq : SquareFree E)
    (C : Circuit) (ao : IsAO2 (n+m) C) (i j : Nat)
    (sound : ∀ X Y, signal C i X Y=true → signal C j X Y=true → Hit E X Y) :
    FourCover (dirty E (signal C i)) ∨ FourCover (dirty E (signal C j)) := by
  exact oneCheap E sq _ _ (signal_mono C ao i) (signal_mono C ao j) sound

theorem outputHit (E : Finset (Fin n × Fin m)) (C : Circuit) (t i j : Nat)
    (ht : t<C.gates.length) (root : C.output=n+m+t) (op : C.gates[t].op=.and)
    (args : C.gates[t].inputs=[i,j]) (hi : i<n+m+t) (hj : j<n+m+t)
    (correct : ∀ x, circuitFun (n+m) C x = decide
      (∃ a b, (a,b)∈E ∧ x (Fin.castAdd m a)=true ∧ x (Fin.natAdd n b)=true))
    (X : Finset (Fin n)) (Y : Finset (Fin m)) :
    Hit E X Y ↔ signal C i X Y=true ∧ signal C j X Y=true := by
  have eq := (correct (encoded X Y)).symm.trans (rootDecomposition C t i j ht root op args hi hj X Y)
  have iff := Bool.eq_iff_iff.mp eq
  simp only [encoded,Fin.addCases_left,Fin.addCases_right, decide_eq_true_eq,Bool.and_eq_true] at iff
  exact (show Hit E X Y ↔ ∃ a b, (a,b)∈E ∧ a∈X ∧ b∈Y from
      ⟨fun ⟨a,ha,b,hb,h⟩ => ⟨a,b,h,ha,hb⟩,fun ⟨a,b,h,ha,hb⟩ => ⟨a,ha,b,hb,h⟩⟩).trans iff

theorem actualAnd (E : Finset (Fin n × Fin m)) (sq : SquareFree E)
    (C : Circuit) (ao : IsAO2 (n+m) C) (t i j : Nat) (ht : t<C.gates.length)
    (root : C.output=n+m+t) (op : C.gates[t].op=.and) (args : C.gates[t].inputs=[i,j])
    (hi : i<n+m+t) (hj : j<n+m+t)
    (correct : ∀ x, circuitFun (n+m) C x = decide
      (∃ a b, (a,b)∈E ∧ x (Fin.castAdd m a)=true ∧ x (Fin.natAdd n b)=true)) :
    FourCover (dirty E (signal C i)) ∨ FourCover (dirty E (signal C j)) := by
  apply soundLimit E sq C ao i j
  intro X Y u v
  exact (outputHit E C t i j ht root op args hi hj correct X Y).mpr ⟨u,v⟩

end PEqualNP.Outside.L_meta_17162.Physical

namespace PEqualNP.Outside.L_meta_17162.Physical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
variable {n m : Nat}

theorem beforeLegal {N : Nat} (C : Circuit) (ao : IsAO2 N C) (t i : Nat) :
    IsAO2 N (⟨C.gates.take t,i⟩ : Circuit) := by
  have incl (g : Gate) (hg : g∈C.gates.take t) : g∈C.gates := by
    rw [←List.take_append_drop t C.gates]
    exact List.mem_append_left _ hg
  refine ⟨fun g hg => ao.1 g (incl g hg),?_,fun g hg => ao.2.2 g (incl g hg)⟩
  intro j hj a ha
  change j < (C.gates.take t).length at hj
  have hjC : j<C.gates.length := by simp only [List.length_take] at hj; omega
  apply ao.2.1 j hjC a
  have same : (C.gates.take t).getD j ⟨GateOp.or,[]⟩ = C.gates.getD j ⟨GateOp.or,[]⟩ := by
    conv_rhs => rw [←List.take_append_drop t C.gates]
    exact (List.getD_append _ _ _ _ hj).symm
  change a ∈ ((C.gates.take t).getD j ⟨GateOp.or,[]⟩).inputs at ha
  change a ∈ (C.gates.getD j ⟨GateOp.or,[]⟩).inputs
  rwa [←same]


end PEqualNP.Outside.L_meta_17162.Physical
namespace PEqualNP.Outside.L_meta_17162.Physical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
variable {n m : Nat}

def quad (H : Finset (Fin n) → Finset (Fin m) → Bool) : Prop :=
  ∀ X Y, H X Y=true → ∃ p∈X, ∃ l∈Y, H {p} {l}=true

theorem exactOffCover (E : Finset (Fin n × Fin m)) (H : Finset (Fin n) → Finset (Fin m) → Bool)
    (full : ∀ X Y, Hit E X Y → H X Y=true) (degree : quad H) (cov : FourCover (dirty E H)) :
    ∃ (U : Finset (Fin n)) (V : Finset (Fin m)), U.card+V.card≤4 ∧
      ∀ X Y, Disjoint X U → Disjoint Y V → (Hit E X Y ↔ H X Y=true) := by
  obtain ⟨U,V,pay,cover⟩ := cov
  refine ⟨U,V,pay,?_⟩
  intro X Y xu yv
  refine ⟨full X Y,?_⟩
  intro yes
  obtain ⟨p,hp,l,hl,h⟩ := degree X Y yes
  refine ⟨p,hp,l,hl,?_⟩
  by_contra wrong
  have mem : (p,l) ∈ dirty E H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,wrong,h⟩
  rcases cover _ mem with pu|lv
  · exact Finset.disjoint_left.mp xu hp pu
  · exact Finset.disjoint_left.mp yv hl lv

theorem fourPins (E : Finset (Fin n × Fin m)) (sq : SquareFree E)
    (C : Circuit) (ao : IsAO2 (n+m) C) (t i j : Nat) (ht : t<C.gates.length)
    (root : C.output=n+m+t) (op : C.gates[t].op=.and) (args : C.gates[t].inputs=[i,j])
    (hi : i<n+m+t) (hj : j<n+m+t)
    (degreeI : quad (signal C i)) (degreeJ : quad (signal C j))
    (correct : ∀ x, circuitFun (n+m) C x = decide
      (∃ a b, (a,b)∈E ∧ x (Fin.castAdd m a)=true ∧ x (Fin.natAdd n b)=true)) :
    ∃ (U : Finset (Fin n)) (V : Finset (Fin m)) (D : Circuit),
      U.card+V.card≤4 ∧ IsAO2 (n+m) D ∧ D.size<C.size ∧
      ∀ X Y, Disjoint X U → Disjoint Y V → (Hit E X Y ↔ circuitFun (n+m) D (encoded X Y)=true) := by
  have dec := outputHit E C t i j ht root op args hi hj correct
  have lift (v : Nat) (hv : v<n+m+t) (deg : quad (signal C v)) (cov : FourCover (dirty E (signal C v)))
      (full : ∀ X Y, Hit E X Y → signal C v X Y=true) :
      ∃ (U : Finset (Fin n)) (V : Finset (Fin m)) (D : Circuit),
        U.card+V.card≤4 ∧ IsAO2 (n+m) D ∧ D.size<C.size ∧
        ∀ X Y, Disjoint X U → Disjoint Y V → (Hit E X Y ↔ circuitFun (n+m) D (encoded X Y)=true) := by
    obtain ⟨U,V,pay,safe⟩ := exactOffCover E _ full deg cov
    let D : Circuit := ⟨C.gates.take t,v⟩
    refine ⟨U,V,D,pay,beforeLegal C ao t v,?_,?_⟩
    · change (C.gates.take t).length < C.gates.length
      rw [List.length_take,Nat.min_eq_left ht.le]
      exact ht
    · intro X Y xu yv
      have eq := getD_wiresFrom_take C.gates (List.ofFn (encoded X Y)) t v ht.le
      simp only [List.length_ofFn,hv,if_true] at eq
      have same : circuitFun (n+m) D (encoded X Y)=signal C v X Y := eq
      rw [same]
      exact safe X Y xu yv
  rcases actualAnd E sq C ao t i j ht root op args hi hj correct with A|B
  · exact lift i hi degreeI A fun X Y h => ((dec X Y).mp h).1
  · exact lift j hj degreeJ B fun X Y h => ((dec X Y).mp h).2

end PEqualNP.Outside.L_meta_17162.Physical

namespace PEqualNP.Outside.L_meta_17162.ThreeSeven
structure Word where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq

def word (f : Fin 3 → Bool) : Word := ⟨f 0,f 1,f 2⟩
def atRow (w : Word) (i : Fin 3) : Bool := ![w.a,w.b,w.c] i
theorem readWord (f : Fin 3 → Bool) (i : Fin 3) : atRow (word f) i = f i := by
  fin_cases i <;> rfl

def words : List Word := [⟨false,false,false⟩,⟨false,false,true⟩,⟨false,true,false⟩,⟨false,true,true⟩,⟨true,false,false⟩,⟨true,false,true⟩,⟨true,true,false⟩,⟨true,true,true⟩]
theorem covers (w : Word) : w∈words := by
  rcases w with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

def pairs : List (Fin 3 × Fin 3) := [(0,1),(0,2),(1,2)]
theorem pairNe : ∀ x ∈ pairs, x.1 ≠ x.2 := by decide
def legal (u v : Word) : Bool := pairs.all fun p =>
  !(atRow u p.1 == atRow v p.1 && atRow u p.2 == atRow v p.2 && atRow u p.1 == atRow u p.2)

def search : Nat → List Word → Bool
  | 0, _ => true
  | k+1, ws => ws.any fun u => search k (ws.filter (legal u))

theorem complete {k : Nat} (ws : List Word) (f : Fin k → Word)
    (m : ∀ i, f i ∈ ws) (ok : ∀ i j, i ≠ j → legal (f i) (f j) = true) :
    search k ws = true := by
  induction k generalizing ws with
  | zero => rfl
  | succ k ih =>
    rw [search,List.any_eq_true]
    refine ⟨f 0,m 0,ih _ (fun i => f i.succ) ?_ ?_⟩
    · intro i
      exact List.mem_filter.mpr ⟨m i.succ,ok 0 i.succ (Fin.succ_ne_zero i).symm⟩
    · intro i j ne
      exact ok _ _ (fun h => ne (Fin.succ_injective _ h))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem noFive : search 7 words = false := by decide +kernel

theorem rectangle (F : Fin 3 → Fin 7 → Bool) :
    ∃ a b i j, a ≠ b ∧ i ≠ j ∧ F a i=F a j ∧ F b i=F b j ∧ F a i=F b i := by
  by_contra h
  let f (j : Fin 7) := word (fun a => F a j)
  have ok (i j : Fin 7) (ne : i ≠ j) : legal (f i) (f j) = true := by
    apply List.all_eq_true.mpr
    rintro ⟨a,b⟩ mem
    have notAll : ¬ (F a i=F a j ∧ F b i=F b j ∧ F a i=F b i) :=
      fun t => h ⟨a,b,i,j,pairNe _ mem,ne,t⟩
    change (!(atRow (f i) a == atRow (f j) a && atRow (f i) b == atRow (f j) b &&
        atRow (f i) a == atRow (f i) b)) = true
    simp only [f,readWord]
    have check : ∀ (u v w z : Bool), ¬(u=v ∧ w=z ∧ u=w) →
        (!(u == v && w == z && u == w)) = true := by decide
    exact check _ _ _ _ notAll
  have bad := complete words f (fun j => covers _) ok
  rw [noFive] at bad
  contradiction

end PEqualNP.Outside.L_meta_17162.ThreeSeven
namespace PEqualNP.Outside.L_meta_17162
variable {n m : Nat}
def HasMatching (k : Nat) (D : Finset (Fin n × Fin m)) : Prop :=
  ∃ (p : Fin k → Fin n) (l : Fin k → Fin m), Function.Injective p ∧ Function.Injective l ∧
    ∀ i, (p i,l i) ∈ D

theorem crossLimit37 (E A B : Finset (Fin n × Fin m)) (sq : SquareFree E)
    (cross : ∀ p l q k, (p,l) ∈ A → (q,k) ∈ B → (p,k) ∈ E ∨ (q,l) ∈ E) :
    ¬(HasMatching 3 A ∧ HasMatching 7 B) := by
  classical
  rintro ⟨⟨p,l,pi,li,hA⟩,⟨q,k,qi,ki,hB⟩⟩
  let f (i : Fin 3) (j : Fin 7) : Bool := decide ((p i,k j) ∈ E)
  obtain ⟨a,b,i,j,ab,ij,h1,h2,h3⟩ := ThreeSeven.rectangle f
  by_cases on : f a i = true
  · have eqs : f a j = true ∧ f b i = true ∧ f b j = true := ⟨h1.symm.trans on,h3.symm.trans on,(h3.trans h2).symm.trans on⟩
    exact sq _ _ _ _ (fun e => ab (pi e)) (fun e => ij (ki e)) ⟨of_decide_eq_true on,
      of_decide_eq_true eqs.1,of_decide_eq_true eqs.2.1,of_decide_eq_true eqs.2.2⟩
  · have off (s : Fin 3) (t : Fin 7) (h : f s t = f a i) : (q t,l s) ∈ E := by
      apply (cross _ _ _ _ (hA s) (hB t)).resolve_left
      intro hit
      exact on (h.symm.trans (show f s t=true from decide_eq_true hit))
    exact sq _ _ _ _ (fun e => ij (qi e)) (fun e => ab (li e)) ⟨off a i rfl,
      off b i h3.symm,off a j h1.symm,off b j (h3.trans h2).symm⟩

theorem matchingN {k : Nat} {D M : Finset (Fin n × Fin m)} (sub : M⊆D)
    (fst : Set.InjOn Prod.fst (M : Set (Fin n × Fin m)))
    (snd : Set.InjOn Prod.snd (M : Set (Fin n × Fin m))) (big : k ≤ M.card) : HasMatching k D := by
  classical
  let ix : Fin k ↪ Fin M.card := ⟨fun i => ⟨i.val,lt_of_lt_of_le i.isLt big⟩,fun _ _ h => Fin.ext (congrArg (fun z : Fin M.card => z.val) h)⟩
  let eqv : M ≃ Fin M.card := Fintype.equivFinOfCardEq (by simp)
  let take (i : Fin k) : M := eqv.symm (ix i)
  have tinj : Function.Injective take := eqv.symm.injective.comp ix.injective
  refine ⟨fun i => (take i).val.1,fun i => (take i).val.2,?_,?_,fun i => sub (take i).property⟩
  · intro i j h
    exact tinj (Subtype.ext (fst (take i).property (take j).property h))
  · intro i j h
    exact tinj (Subtype.ext (snd (take i).property (take j).property h))


def AtMostCover (k : Nat) (D : Finset (Fin n × Fin m)) : Prop :=
  ∃ (U : Finset (Fin n)) (V : Finset (Fin m)), U.card+V.card ≤ k ∧ ∀ e∈D, e.1∈U ∨ e.2∈V
theorem shortCover (k : Nat) (D : Finset (Fin n × Fin m)) (h : ¬ HasMatching (k+1) D) : AtMostCover k D := by
  obtain ⟨M,U,V,sub,fi,si,cov,price⟩ := matchingCover n m D
  refine ⟨U,V,?_,cov⟩
  by_contra big
  exact h (matchingN sub fi si (by omega))
theorem asymmetricCover (E A B : Finset (Fin n × Fin m)) (sq : SquareFree E)
    (cross : ∀ p l q k, (p,l) ∈ A → (q,k) ∈ B → (p,k) ∈ E ∨ (q,l) ∈ E) :
    AtMostCover 2 A ∨ AtMostCover 2 B ∨ (AtMostCover 6 A ∧ AtMostCover 6 B) := by
  by_cases a : HasMatching 3 A
  · by_cases b : HasMatching 3 B
    · refine .inr (.inr ⟨shortCover 6 A ?_,shortCover 6 B ?_⟩)
      · intro seven
        exact crossLimit37 E B A sq (fun _ _ _ _ h1 h2 => (cross _ _ _ _ h2 h1).symm) ⟨b,seven⟩
      · intro seven
        exact crossLimit37 E A B sq cross ⟨a,seven⟩
    · exact .inr (.inl (shortCover 2 B b))
  · exact .inl (shortCover 2 A a)
namespace Physical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
theorem sound37 (E : Finset (Fin n × Fin m)) (sq : SquareFree E)
    (C : Circuit) (ao : IsAO2 (n+m) C) (i j : Nat)
    (sound : ∀ X Y, signal C i X Y=true → signal C j X Y=true → Hit E X Y) :
    AtMostCover 2 (dirty E (signal C i)) ∨ AtMostCover 2 (dirty E (signal C j)) ∨
    (AtMostCover 6 (dirty E (signal C i)) ∧ AtMostCover 6 (dirty E (signal C j))) :=
  asymmetricCover E _ _ sq (dirtyCross E _ _ (signal_mono C ao i) (signal_mono C ao j) sound)
end Physical
end PEqualNP.Outside.L_meta_17162
