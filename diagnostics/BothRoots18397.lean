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

namespace PEqualNP.Outside.L_meta_18397.Physical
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

def Least (N : Nat) (C : Circuit) : Prop := ∀ D, IsAO2 N D →
  (∀ x, circuitFun N D x = circuitFun N C x) → C.size ≤ D.size

theorem encodedSurj (x : Fin (n+m) → Bool) : ∃ X Y, encoded X Y=x := by
  let X := Finset.univ.filter fun a : Fin n => x (Fin.castAdd m a)=true
  let Y := Finset.univ.filter fun b : Fin m => x (Fin.natAdd n b)=true
  refine ⟨X,Y,?_⟩
  funext z
  cases z using Fin.addCases with
  | left i => simp [encoded,X]
  | right j => simp [encoded,Y]

theorem beforeDiffers (C : Circuit) (ao : IsAO2 (n+m) C) (least : Least (n+m) C)
    (t i : Nat) (ht : t<C.gates.length) (hi : i<n+m+t) :
    ∃ X : Finset (Fin n), ∃ Y : Finset (Fin m),
      signal C i X Y ≠ circuitFun (n+m) C (encoded X Y) := by
  classical
  by_contra! agree
  let D : Circuit := ⟨C.gates.take t,i⟩
  have cost := least D (beforeLegal C ao t i) (by
    intro x
    obtain ⟨X,Y,rfl⟩ := encodedSurj x
    have eq := getD_wiresFrom_take C.gates (List.ofFn (encoded X Y)) t i ht.le
    simp only [List.length_ofFn,hi,if_true] at eq
    exact eq.trans (agree X Y))
  change C.gates.length ≤ (C.gates.take t).length at cost
  rw [List.length_take] at cost
  omega

end PEqualNP.Outside.L_meta_18397.Physical
namespace PEqualNP.Outside.L_meta_18397.Physical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
variable {n m : Nat}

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

end PEqualNP.Outside.L_meta_18397.Physical
namespace PEqualNP.Outside.L_meta_18397
variable {n m : Nat}
def far (E : Finset (Fin n × Fin m)) (X : Finset (Fin n)) (Y : Finset (Fin m))
    (A : Finset (Fin n)) (B : Finset (Fin m)) : Prop :=
  (∀ p∈X, ∀ b∈B, (p,b)∉E) ∧ (∀ a∈A, ∀ l∈Y, (a,l)∉E)

theorem avoidUnion (E : Finset (Fin n × Fin m)) (X : Finset (Fin n)) (Y : Finset (Fin m))
    (bad : ¬Hit E X Y) (A : Finset (Fin n)) (B : Finset (Fin m)) (quiet : far E X Y A B) :
    Hit E (X∪A) (Y∪B) ↔ Hit E A B := by
  constructor
  · rintro ⟨p,hp,l,hl,e⟩
    rcases Finset.mem_union.mp hp with px|pa <;> rcases Finset.mem_union.mp hl with ly|lb
    · exact False.elim (bad ⟨p,px,l,ly,e⟩)
    · exact False.elim (quiet.1 p px l lb e)
    · exact False.elim (quiet.2 p pa l ly e)
    · exact ⟨p,pa,l,lb,e⟩
  · rintro ⟨p,hp,l,hl,e⟩
    exact ⟨p,Finset.mem_union_right _ hp,l,Finset.mem_union_right _ hl,e⟩

theorem otherExact (E : Finset (Fin n × Fin m))
    (H K : Finset (Fin n) → Finset (Fin m) → Bool)
    (hH : ∀ X X' Y Y', X⊆X' → Y⊆Y' → H X Y=true → H X' Y'=true)
    (hK : ∀ X X' Y Y', X⊆X' → Y⊆Y' → K X Y=true → K X' Y'=true)
    (rep : ∀ X Y, Hit E X Y ↔ H X Y=true ∧ K X Y=true)
    (X : Finset (Fin n)) (Y : Finset (Fin m)) (dirtyH : H X Y=true) (bad : ¬Hit E X Y)
    (A : Finset (Fin n)) (B : Finset (Fin m)) (quiet : far E X Y A B) :
    Hit E A B ↔ K A B=true := by
  refine ⟨fun t => ((rep _ _).mp t).2,?_⟩
  intro yes
  apply (avoidUnion E X Y bad A B quiet).mp
  apply (rep _ _).mpr
  exact ⟨hH _ _ _ _ Finset.subset_union_left Finset.subset_union_left dirtyH,
    hK _ _ _ _ Finset.subset_union_right Finset.subset_union_right yes⟩

end PEqualNP.Outside.L_meta_18397
namespace PEqualNP.Outside.L_meta_18397.Physical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
variable {n m : Nat}

theorem actualDescent (E : Finset (Fin n × Fin m)) (C : Circuit) (ao : IsAO2 (n+m) C)
    (least : Least (n+m) C) (t i j : Nat) (ht : t<C.gates.length)
    (root : C.output=n+m+t) (op : C.gates[t].op=.and) (args : C.gates[t].inputs=[i,j])
    (hi : i<n+m+t) (hj : j<n+m+t)
    (correct : ∀ x, circuitFun (n+m) C x = decide
      (∃ a b, (a,b)∈E ∧ x (Fin.castAdd m a)=true ∧ x (Fin.natAdd n b)=true)) :
    ∃ X Y D, ¬ Hit E X Y ∧ signal C i X Y=true ∧ IsAO2 (n+m) D ∧ D.size<C.size ∧
      ∀ A B, far E X Y A B → (Hit E A B ↔ circuitFun (n+m) D (encoded A B)=true) := by
  obtain ⟨X,Y,diff⟩ := beforeDiffers C ao least t i ht hi
  have decomp := rootDecomposition C t i j ht root op args hi hj X Y
  have yes : signal C i X Y=true := by
    cases hh : signal C i X Y <;> simp_all
  have no : ¬Hit E X Y := by
    intro hit
    have on := (outputHit E C t i j ht root op args hi hj correct X Y).mp hit
    apply diff
    simp [decomp,on.1,on.2]
  let D : Circuit := ⟨C.gates.take t,j⟩
  refine ⟨X,Y,D,no,yes,beforeLegal C ao t j,?_,?_⟩
  · change (C.gates.take t).length < C.gates.length
    rw [List.length_take,Nat.min_eq_left ht.le]
    exact ht
  · intro A B quiet
    have decoded := getD_wiresFrom_take C.gates (List.ofFn (encoded A B)) t j ht.le
    simp only [List.length_ofFn,hj,if_true] at decoded
    have eq : circuitFun (n+m) D (encoded A B)=signal C j A B := decoded
    rw [eq]
    exact otherExact E (signal C i) (signal C j) (signal_mono C ao i) (signal_mono C ao j)
      (outputHit E C t i j ht root op args hi hj correct) X Y yes no A B quiet

end PEqualNP.Outside.L_meta_18397.Physical
namespace PEqualNP.Outside.L_meta_18397.Physical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
variable {n m : Nat}

def missingEdges (E : Finset (Fin n × Fin m)) (C : Circuit) (v : Nat) :=
  E.filter fun e => signal C v {e.1} {e.2}=false

theorem orDecomposition (C : Circuit) (t i j : Nat) (ht : t<C.gates.length)
    (root : C.output = n+m+t) (op : C.gates[t].op=.or) (args : C.gates[t].inputs=[i,j])
    (hi : i<n+m+t) (hj : j<n+m+t) (X : Finset (Fin n)) (Y : Finset (Fin m)) :
    circuitFun (n+m) C (encoded X Y) = (signal C i X Y || signal C j X Y) := by
  let w := List.ofFn (encoded X Y)
  have hw : w.length=n+m := by simp [w]
  have gate := getD_wiresFrom_gate C.gates w t ht
  rw [hw,op,args] at gate
  change (wiresFrom C.gates w).getD C.output false = _
  rw [root,gate]
  simp [signal,w,GateOp.eval,hi,hj]

theorem orSlice (E : Finset (Fin n × Fin m)) (C : Circuit) (ao : IsAO2 (n+m) C)
    (t i j : Nat) (ht : t<C.gates.length) (root : C.output=n+m+t)
    (op : C.gates[t].op=.or) (args : C.gates[t].inputs=[i,j]) (hi : i<n+m+t) (hj : j<n+m+t)
    (correct : ∀ x, circuitFun (n+m) C x = decide
      (∃ a b, (a,b)∈E ∧ x (Fin.castAdd m a)=true ∧ x (Fin.natAdd n b)=true)) :
    Disjoint (missingEdges E C i) (missingEdges E C j) ∧
    ∀ v ∈ [i,j], ∃ (D : Circuit), IsAO2 (n+m) D ∧ D.size < C.size ∧
      ∀ X Y, ¬ Hit (missingEdges E C v) X Y → (Hit E X Y ↔ circuitFun (n+m) D (encoded X Y)=true) := by
  have split (X : Finset (Fin n)) (Y : Finset (Fin m)) :
      Hit E X Y ↔ signal C i X Y=true ∨ signal C j X Y=true := by
    have eq := (correct (encoded X Y)).symm.trans (orDecomposition C t i j ht root op args hi hj X Y)
    have iff := Bool.eq_iff_iff.mp eq
    simp only [encoded,Fin.addCases_left,Fin.addCases_right,decide_eq_true_eq,Bool.or_eq_true] at iff
    exact (show Hit E X Y ↔ ∃ a b, (a,b)∈E ∧ a∈X ∧ b∈Y from
      ⟨fun ⟨a,ha,b,hb,h⟩ => ⟨a,b,h,ha,hb⟩,fun ⟨a,b,h,ha,hb⟩ => ⟨a,ha,b,hb,h⟩⟩).trans iff
  constructor
  · apply Finset.disjoint_left.mpr
    intro e left right
    obtain ⟨ed,lf⟩ := Finset.mem_filter.mp left
    have rt := (Finset.mem_filter.mp right).2
    have pos := (split {e.1} {e.2}).mp ⟨e.1,by simp,e.2,by simp,ed⟩
    rcases pos with p|p <;> simp_all
  · intro v mem
    have vmem : v=i ∨ v=j := by simpa using mem
    have hv : v<n+m+t := by rcases vmem with rfl|rfl <;> assumption
    let D : Circuit := ⟨C.gates.take t,v⟩
    refine ⟨D,beforeLegal C ao t v,?_,?_⟩
    · change (C.gates.take t).length < C.gates.length
      rw [List.length_take,Nat.min_eq_left ht.le]
      exact ht
    · intro X Y quiet
      have eq := getD_wiresFrom_take C.gates (List.ofFn (encoded X Y)) t v ht.le
      simp only [List.length_ofFn,hv,if_true] at eq
      have same : circuitFun (n+m) D (encoded X Y)=signal C v X Y := eq
      rw [same]
      constructor
      · rintro ⟨a,ha,b,hb,edge⟩
        have on : signal C v {a} {b}=true := by
          cases e : signal C v {a} {b} with
          | true => rfl
          | false => exact False.elim (quiet ⟨a,ha,b,hb,Finset.mem_filter.mpr ⟨edge,e⟩⟩)
        exact signal_mono C ao v _ _ _ _ (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_subset_iff.mpr hb) on
      · intro on
        apply (split _ _).mpr
        rcases vmem with rfl|rfl
        · exact Or.inl on
        · exact Or.inr on

end PEqualNP.Outside.L_meta_18397.Physical
