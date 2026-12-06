import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2444

open Equiv Finset Relation

variable {S : Type}
abbrev W (S : Type) := Fin 9 → Perm S
abbrev G (S : Type) := Fin 8 → Perm S
abbrev Z (S : Type) := Perm S × Perm S
def src : Fin 9 → Fin 8 := ![0,1,2,3,4,5,6,7,0]
def dst : Fin 9 → Fin 8 := ![1,2,3,0,5,6,7,4,4]
def norm (z : Z S) : W S := ![1,1,1,z.1,1,1,1,z.2,1]
def edge (w : W S) (u v : Fin 8 × S) :=
  ∃ e, u.1 = src e ∧ v.1 = dst e ∧ w e u.2 = v.2
def adj (w : W S) (u v : Fin 8 × S) := edge w u v ∨ edge w v u
def Conn (w : W S) := ∀ x y, ReflTransGen (adj w) x y
def step (z : Z S) (u v : S) := z.1 u = v ∨ z.2 u = v ∨ z.1 v = u ∨ z.2 v = u
def TransitivePair (z : Z S) := ∀ x y, ReflTransGen (step z) x y

private theorem normConn (z : Z S) : Conn (norm z) ↔ TransitivePair z := by
  let P := ReflTransGen (adj (norm z))
  have rev {u v} (h : P u v) : P v u := by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.head (Or.symm h)
  have jump (e : Fin 9) (x : S) : P (src e,x) (dst e,norm z e x) :=
    .single (.inl ⟨e,rfl,rfl,rfl⟩)
  have tree (v : Fin 8) (x : S) : P (0,x) (v,x) := by
    fin_cases v
    · exact .refl
    · exact jump 0 x
    · exact (jump 0 x).trans (jump 1 x)
    · exact ((jump 0 x).trans (jump 1 x)).trans (jump 2 x)
    · exact jump 8 x
    · exact (jump 8 x).trans (jump 4 x)
    · exact ((jump 8 x).trans (jump 4 x)).trans (jump 5 x)
    · exact (((jump 8 x).trans (jump 4 x)).trans (jump 5 x)).trans (jump 6 x)
  constructor
  · intro h x y
    have same {u v : S} (hh : u = v) : ReflTransGen (step z) u v := hh ▸ .refl
    apply ReflTransGen.lift' Prod.snd (r := adj (norm z)) (p := step z) _ (0,x) (0,y) (h _ _)
    rintro u v (⟨e,_,_,he⟩ | ⟨e,_,_,he⟩) <;> fin_cases e <;>
      first | exact same he | exact same he.symm |
        exact .single (.inl he) | exact .single (.inr (.inl he)) |
        exact .single (.inr (.inr (.inl he))) | exact .single (.inr (.inr (.inr he)))
  · intro h u v
    have l (x : S) : P (0,x) (0,z.1 x) := (tree 3 x).trans (jump 3 x)
    have r (x : S) : P (0,x) (0,z.2 x) :=
      ((tree 7 x).trans (jump 7 x)).trans (rev (tree 4 _))
    apply (rev (tree u.1 u.2)).trans
    apply ReflTransGen.trans _ (tree v.1 v.2)
    apply ReflTransGen.lift' (fun x => ((0 : Fin 8),x)) _ _ _ (h u.2 v.2)
    rintro x y (rfl | rfl | rfl | rfl)
    · exact l x
    · exact r x
    · exact rev (l y)
    · exact rev (r y)

def twist (g : G S) (w : W S) : W S := fun e => g (dst e) * w e * (g (src e))⁻¹

private theorem transport (g : G S) (w : W S) (h : Conn w) : Conn (twist g w) := by
  let f (v : Fin 8 × S) := (v.1, g v.1 v.2)
  have fw (u v) (he : edge w u v) : edge (twist g w) (f u) (f v) := by
    obtain ⟨e,hu,hv,hx⟩ := he
    exact ⟨e,hu,hv,by simp [f,twist,hu,hv,hx]⟩
  intro u v
  have hh := ReflTransGen.lift (p := adj (twist g w)) f
    (fun u v (hh : adj w u v) => hh.imp (fw u v) (fw v u))
    (u.1,(g u.1)⁻¹ u.2) (v.1,(g v.1)⁻¹ v.2) (h _ _)
  simpa [Function.onFun,f] using hh

private theorem twistConn (g : G S) (z : Z S) : Conn (twist g (norm z)) ↔ TransitivePair z := by
  rw [← normConn]
  refine ⟨fun h => ?_, transport g _⟩
  have eq : twist (fun i => (g i)⁻¹) (twist g (norm z)) = norm z := by
    funext e
    simp [twist,mul_assoc]
  exact eq ▸ transport (fun i => (g i)⁻¹) _ h

def frames (w : W S) (k : Perm S) : G S :=
  ![k,w 0*k,w 1*(w 0*k),w 2*(w 1*(w 0*k)),
    w 8*k,w 4*(w 8*k),w 5*(w 4*(w 8*k)),w 6*(w 5*(w 4*(w 8*k)))]
def loops (w : W S) (g : G S) : Z S :=
  ((g 0)⁻¹*w 3*g 3,(g 4)⁻¹*w 7*g 7)

def coordinates : (Z S × G S) ≃ (W S × Perm S) where
  toFun := fun ⟨z,g⟩ => (twist g (norm z),g 0)
  invFun := fun ⟨w,k⟩ => (loops w (frames w k),frames w k)
  left_inv := by
    rintro ⟨z,g⟩
    have h : frames (twist g (norm z)) (g 0) = g := by
      funext i
      fin_cases i <;> simp [frames,twist,src,dst,norm,mul_assoc]
    change (loops _ (frames (twist g (norm z)) (g 0)),frames (twist g (norm z)) (g 0)) = _
    rw [h]
    simp [loops,twist,src,dst,norm,mul_assoc]
  right_inv := by
    rintro ⟨w,k⟩
    refine Prod.ext ?_ rfl
    funext e
    fin_cases e <;> simp [frames,loops,twist,src,dst,norm,mul_assoc]

def keep {I : Type} (f : S → I) : Subgroup (Perm S) where
  carrier := {g | ∀ x, f (g x) = f x}
  one_mem' := fun _ => rfl
  mul_mem' := fun ha hb x => (ha _).trans (hb x)
  inv_mem' := fun {g} hg x => by simpa using (hg (g⁻¹ x)).symm

variable (R C : Subgroup (Perm S))
def Gauge (g : G S) := ∀ v : Fin 8, g v ∈ (if v.val < 4 then R else C)
def Respect (w : W S) := ∀ e : Fin 9, (e.val < 4 → w e ∈ R) ∧
  (4 ≤ e.val → e.val < 8 → w e ∈ C)
def Root (w : W S) (k : Perm S) := k ∈ R ∧ w 8 * k ∈ C
def PairOK (z : Z S) := (z.1 ∈ R ∧ z.2 ∈ C) ∧ TransitivePair z

private theorem forward {z : Z S} {g : G S} (hz : PairOK R C z) (hg : Gauge R C g) :
    Respect R C (twist g (norm z)) ∧ Conn (twist g (norm z)) ∧ Root R C (twist g (norm z)) (g 0) := by
  have hr (i : Fin 8) (h : i.val < 4) : g i ∈ R := by simpa [h] using hg i
  have hc (i : Fin 8) (h : ¬ i.val < 4) : g i ∈ C := by simpa [h] using hg i
  refine ⟨?_,(twistConn _ _).2 hz.2,hr 0 (by decide),?_⟩
  · intro e
    fin_cases e <;> simp [twist,norm,src,dst] <;>
      repeat' first | apply Subgroup.mul_mem | apply Subgroup.inv_mem |
        exact hr _ (by decide) | exact hc _ (by decide) | exact hz.1.1 | exact hz.1.2
  · simpa [twist,norm,src,dst] using hc 4 (by decide)

private theorem backward {w : W S} {k : Perm S} (hw : Respect R C w) (hconn : Conn w)
    (hk : Root R C w k) : PairOK R C (loops w (frames w k)) ∧ Gauge R C (frames w k) := by
  have hr (i : Fin 9) (h : i.val < 4) := (hw i).1 h
  have hc (i : Fin 9) (h : 4 ≤ i.val) (h' : i.val < 8) := (hw i).2 h h'
  have gauge : Gauge R C (frames w k) := by
    intro i
    fin_cases i <;> simp [frames] <;>
      repeat' first | exact hk.1 | exact hk.2 | apply Subgroup.mul_mem |
        exact hr _ (by decide) | exact hc _ (by decide) (by decide)
  have he := congrArg Prod.fst (coordinates.apply_symm_apply (w,k))
  change twist (frames w k) (norm (loops w (frames w k))) = w at he
  refine ⟨⟨⟨?_,?_⟩,(twistConn _ _).1 (he.symm ▸ hconn)⟩,gauge⟩
  · exact R.mul_mem (R.mul_mem (R.inv_mem hk.1) (hr 3 (by decide))) (by simpa using gauge 3)
  · exact C.mul_mem (C.mul_mem (C.inv_mem hk.2) (hc 7 (by decide) (by decide))) (by simpa using gauge 7)

def fiberMaps {I : Type} (f t : S → I) :
    {k : Perm S // ∀ x, t (k x) = f x} ≃ (∀ i, {x // f x = i} ≃ {x // t x = i}) where
  toFun k i := k.val.subtypeEquiv (fun x => by rw [k.property x])
  invFun e := ⟨ofFiberEquiv e,ofFiberEquiv_map e⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv e := by
    funext i
    apply Equiv.ext
    rintro ⟨x,rfl⟩
    rfl

private theorem fiberCount {I : Type} [Fintype I] [Fintype S] (f t : S → I)
    (h : ∀ i, Nat.card {x // f x = i} = Nat.card {x // t x = i}) :
    Nat.card {k : Perm S // ∀ x, t (k x) = f x} = ∏ i, (Nat.card {x // f x = i}).factorial := by
  classical
  rw [Nat.card_congr (fiberMaps f t), Nat.card_pi]
  apply prod_congr rfl
  intro i _
  simp only [Nat.card_eq_fintype_card] at *
  exact Fintype.card_equiv (Fintype.equivOfCardEq (h i))

variable {a b : Nat} (n : Fin a × Fin b → Nat)
abbrev Sheet := (p : Fin a × Fin b) × Fin (n p)
def row (x : Sheet n) := x.1.1
def col (x : Sheet n) := x.1.2
def mixed (w : W (Sheet n)) (x : Sheet n) := (row n x,col n (w 8 x))
def Table (w : W (Sheet n)) := ∀ p, Nat.card {x // mixed n w x = p} = n p

private theorem cellCount (p : Fin a × Fin b) :
    Nat.card {x : Sheet n // x.1 = p} = n p := by
  rw [Nat.card_congr (sigmaSubtype p),Nat.card_fin]

private def rootMaps (w : W (Sheet n)) :
    {k // Root (keep (row n)) (keep (col n)) w k} ≃
      {k : Perm (Sheet n) // ∀ x, mixed n w (k x) = x.1} :=
  subtypeEquivRight fun _ => ⟨fun h x => Prod.ext (h.1 x) (h.2 x),
    fun h => ⟨fun x => (Prod.ext_iff.mp (h x)).1,fun x => (Prod.ext_iff.mp (h x)).2⟩⟩

private theorem tableOfRoot {w : W (Sheet n)} {k} (hk : Root (keep (row n)) (keep (col n)) w k) :
    Table n w := by
  let e := fiberMaps _ _ (rootMaps n w ⟨k,hk⟩)
  intro p
  exact (Nat.card_congr (e p)).symm.trans (cellCount n p)

private theorem rootCount {w : W (Sheet n)} (h : Table n w) :
    Nat.card {k // Root (keep (row n)) (keep (col n)) w k} = ∏ p, (n p).factorial := by
  rw [Nat.card_congr (rootMaps n w),fiberCount]
  · simp_rw [cellCount]
  · intro p
    exact (cellCount n p).trans (h p).symm

private def rowFiber (i : Fin a) : {x : Sheet n // row n x = i} ≃ ((j : Fin b) × Fin (n (i,j))) where
  toFun := fun ⟨⟨⟨u,j⟩,k⟩,h⟩ => ⟨j, (show u = i from h) ▸ k⟩
  invFun := fun ⟨j,k⟩ => ⟨⟨(i,j),k⟩,rfl⟩
  left_inv := by rintro ⟨⟨⟨u,j⟩,k⟩,h⟩; change u = i at h; subst u; rfl
  right_inv := by intro x; rfl

private def colFiber (j : Fin b) : {x : Sheet n // col n x = j} ≃ ((i : Fin a) × Fin (n (i,j))) where
  toFun := fun ⟨⟨⟨i,v⟩,k⟩,h⟩ => ⟨i, (show v = j from h) ▸ k⟩
  invFun := fun ⟨i,k⟩ => ⟨⟨(i,j),k⟩,rfl⟩
  left_inv := by rintro ⟨⟨⟨i,v⟩,k⟩,h⟩; change v = j at h; subst v; rfl
  right_inv := by intro x; rfl

private theorem gaugeCount [Finite S] : Nat.card {g // Gauge R C g} =
    (Nat.card R * Nat.card C)^4 := by
  unfold Gauge
  rw [Nat.card_congr (@subtypePiEquivPi (Fin 8) (fun _ => Perm S)
    (fun v p => p ∈ if v.val < 4 then R else C)),Nat.card_pi]
  simp [Fin.prod_univ_succ,pow_succ, Nat.mul_comm,Nat.mul_left_comm]

def Phys (w : W (Sheet n)) :=
  Respect (keep (row n)) (keep (col n)) w ∧ Table n w ∧ Conn w

private def counted :
    {z // PairOK (keep (row n)) (keep (col n)) z} × {g // Gauge (keep (row n)) (keep (col n)) g} ≃
    (w : {w // Phys n w}) × {k // Root (keep (row n)) (keep (col n)) w.1 k} where
  toFun := fun ⟨⟨z,hz⟩,⟨g,hg⟩⟩ => by
    obtain ⟨hw,hc,hk⟩ := forward _ _ hz hg
    exact ⟨⟨_,hw,tableOfRoot n hk,hc⟩,⟨_,hk⟩⟩
  invFun := fun ⟨⟨w,hw⟩,⟨k,hk⟩⟩ => by
    obtain ⟨hz,hg⟩ := backward _ _ hw.1 hw.2.2 hk
    exact (⟨_,hz⟩,⟨_,hg⟩)
  left_inv := by
    rintro ⟨⟨z,hz⟩,⟨g,hg⟩⟩
    have h := coordinates.symm_apply_apply (z,g)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  right_inv := by
    rintro ⟨⟨w,hw⟩,⟨k,hk⟩⟩
    have h := coordinates.apply_symm_apply (w,k)
    have extSig {α β : Type} {p : α → Prop} {q : α → β → Prop}
        (u v : (a : Subtype p) × {b // q a b})
        (he : (u.1.val,u.2.val) = (v.1.val,v.2.val)) : u = v := by
      rcases u with ⟨⟨u,hu⟩,⟨s,hs⟩⟩
      rcases v with ⟨⟨v,hv⟩,⟨t,ht⟩⟩
      obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp he
      rfl
    exact extSig _ _ h

private theorem keepCount {I : Type} [Fintype I] [Fintype S] (f : S → I) :
    Nat.card (keep f) = ∏ i, (Nat.card {x // f x = i}).factorial :=
  fiberCount f f (fun _ => rfl)

private theorem totalCount :
    Nat.card {w // Phys n w} * (∏ p, (n p).factorial) =
    Nat.card {z // PairOK (keep (row n)) (keep (col n)) z} *
      ((∏ i, (∑ j, n (i,j)).factorial) * ∏ j, (∑ i, n (i,j)).factorial)^4 := by
  classical
  have h := (Nat.card_congr (counted n)).symm
  rw [Nat.card_prod,gaugeCount,keepCount,keepCount,Nat.card_sigma] at h
  have root (w : {w // Phys n w}) := rootCount n w.property.2.1
  simp_rw [root] at h
  have hr (i : Fin a) : Nat.card {x // row n x = i} = ∑ j, n (i,j) := by
    rw [Nat.card_congr (rowFiber n i),Nat.card_sigma]
    simp
  have hc (j : Fin b) : Nat.card {x // col n x = j} = ∑ i, n (i,j) := by
    rw [Nat.card_congr (colFiber n j),Nat.card_sigma]
    simp
  simp_rw [hr,hc] at h
  simpa [Nat.card_eq_fintype_card] using h

private theorem countFilter {α : Type} [Fintype α] (p q : α → Prop) [DecidablePred p]
    (h : ∀ x, p x ↔ q x) : (univ.filter p).card = Nat.card (Subtype q) := by
  classical
  rw [← Nat.card_congr (subtypeEquivRight h),Nat.card_eq_fintype_card,Fintype.card_subtype]

end PEqualNP.Outside.L_lib_2444

open PEqualNP.Outside.L_lib_2444 in
theorem PEqualNP.Outside.L_lib_2444 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (a b : Nat) (n : Fin a × Fin b → Nat), 0 < ∑ p, n p →
  let S := (p : Fin a × Fin b) × Fin (n p)
  let row := fun (x : S) => x.1.1
  let col := fun (x : S) => x.1.2
  let src : Fin 9 → Fin 8 := ![0,1,2,3,4,5,6,7,0]
  let dst : Fin 9 → Fin 8 := ![1,2,3,0,5,6,7,4,4]
  let physical := (Finset.univ.filter (fun w : Fin 9 → Equiv.Perm S =>
    (∀ e x, (e.val < 4 → row (w e x) = row x) ∧
      (4 ≤ e.val → e.val < 8 → col (w e x) = col x)) ∧
    (∀ p, (Finset.univ.filter (fun x : S => (row x, col (w 8 x)) = p)).card = n p) ∧
    let arc := fun (x y : Fin 8 × S) => ∃ e, x.1 = src e ∧ y.1 = dst e ∧ w e x.2 = y.2
    ∀ x y, Relation.ReflTransGen (fun u v => arc u v ∨ arc v u) x y)).card
  let trans := (Finset.univ.filter (fun z : Equiv.Perm S × Equiv.Perm S =>
    (∀ x, row (z.1 x) = row x ∧ col (z.2 x) = col x) ∧
    ∀ x y, Relation.ReflTransGen (fun u v => z.1 u = v ∨ z.2 u = v ∨ z.1 v = u ∨ z.2 v = u) x y)).card
  let A := ∏ i : Fin a, Nat.factorial (∑ j : Fin b, n (i,j))
  let B := ∏ j : Fin b, Nat.factorial (∑ i : Fin a, n (i,j))
  physical * (∏ p, Nat.factorial (n p)) = trans * (A*B)^4) := by
  classical
  intro a b n _
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  dsimp only
  refine (congrArg (fun t : Nat => t * _) ?_).trans
    ((totalCount n).trans (congrArg (fun t : Nat => t * _) ?_))
  · apply countFilter
    intro w
    change ((∀ e x, _ ∧ _) ∧ (∀ p, _) ∧ Conn w) ↔ Respect _ _ w ∧ Table n w ∧ Conn w
    have hh (p : Fin a × Fin b) := countFilter (fun x => mixed n w x = p) _ (fun _ => Iff.rfl)
    unfold Table
    change ((∀ e x, _ ∧ _) ∧ (∀ p, (Finset.univ.filter (fun x => mixed n w x = p)).card = _) ∧ _) ↔ _
    simp only [hh]
    constructor
    · rintro ⟨he,ht,hc⟩
      exact ⟨fun e => ⟨fun h x => (he e x).1 h, fun h h' x => (he e x).2 h h'⟩,ht,hc⟩
    · rintro ⟨he,ht,hc⟩
      exact ⟨fun e x => ⟨fun h => (he e).1 h x, fun h h' => (he e).2 h h' x⟩,ht,hc⟩
  · symm
    apply countFilter
    intro z
    constructor
    · rintro ⟨hp,hc⟩
      exact ⟨⟨fun x => (hp x).1,fun x => (hp x).2⟩,hc⟩
    · rintro ⟨⟨hr,hc⟩,ht⟩
      exact ⟨fun x => ⟨hr x,hc x⟩,ht⟩
