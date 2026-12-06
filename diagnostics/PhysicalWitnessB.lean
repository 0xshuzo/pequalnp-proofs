import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CliquePacked

open PEqualNP.CircuitLowerBounds

-- The desk orders edges by successive triangular rows.
def edgeIndex {n : Nat} (i j : Fin n) : Nat := j.val*(j.val-1)/2+i.val

theorem edgeIndex_eq {n : Nat} (i j : Fin n) : edgeIndex i j = j.val.choose 2+i.val := by
  simp [edgeIndex,Nat.choose_two_right]

theorem chooseTwo_succ (j : Nat) : (j+1).choose 2 = j.choose 2+j := by
  simp only [Nat.choose_succ_succ' j 1,Nat.choose_one_right,Nat.add_comm]

theorem edgeIndex_lt {n : Nat} (i j : Fin n) (order : i < j) : edgeIndex i j < n.choose 2 := by
  rw [edgeIndex_eq]
  have below : j.val.choose 2+i.val < (j.val+1).choose 2 := by rw [chooseTwo_succ]; omega
  exact below.trans_le (Nat.choose_le_choose 2 (by have := j.isLt; omega))

theorem edgeIndex_injective {n : Nat} {i j u v : Fin n} (left : i < j) (right : u < v)
    (equal : edgeIndex i j = edgeIndex u v) : i = u ∧ j = v := by
  have jEq : j = v := by
    rcases lt_trichotomy j v with small|same|big
    · have near : edgeIndex i j < (j.val+1).choose 2 := by rw [edgeIndex_eq,chooseTwo_succ]; omega
      have next : (j.val+1).choose 2 ≤ v.val.choose 2 := Nat.choose_le_choose 2 (by omega)
      simp only [edgeIndex_eq] at near equal
      omega
    · exact same
    · have near : edgeIndex u v < (v.val+1).choose 2 := by rw [edgeIndex_eq,chooseTwo_succ]; omega
      have next : (v.val+1).choose 2 ≤ j.val.choose 2 := Nat.choose_le_choose 2 (by omega)
      simp only [edgeIndex_eq] at near equal
      omega
  subst v
  rw [edgeIndex_eq,edgeIndex_eq] at equal
  exact ⟨Fin.ext (by omega),rfl⟩

theorem edgeIndex_exists {n q : Nat} (valid : q < n.choose 2) :
    ∃ i j : Fin n, i < j ∧ edgeIndex i j = q := by
  induction n with
  | zero => simp at valid
  | succ n ih =>
    by_cases early : q < n.choose 2
    · obtain ⟨i,j,ordered,right⟩ := ih early
      exact ⟨i.castSucc,j.castSucc,ordered,right⟩
    · have rowLength : q-n.choose 2 < n := by rw [chooseTwo_succ] at valid; omega
      let i : Fin (n+1) := ⟨q-n.choose 2,by omega⟩
      refine ⟨i,Fin.last n,?_,?_⟩
      · exact rowLength
      · rw [edgeIndex_eq]
        change n.choose 2+(q-n.choose 2) = q
        omega

noncomputable def graphBits {n : Nat} (adj : Fin n → Fin n → Prop) : List Bool := by
  classical
  exact List.ofFn (fun k : Fin (n.choose 2) => decide (∃ i j : Fin n, i < j ∧ edgeIndex i j = k.val ∧ adj i j))

@[simp] theorem graphBits_length {n : Nat} (adj : Fin n → Fin n → Prop) :
    (graphBits adj).length = n.choose 2 := by simp [graphBits]

theorem graphBits_read {n : Nat} (adj : Fin n → Fin n → Prop) {i j : Fin n} (order : i < j) :
    (graphBits adj).getD (edgeIndex i j) false = true ↔ adj i j := by
  classical
  have inRange := edgeIndex_lt i j order
  simp only [graphBits,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left inRange,
    Option.getD_some,decide_eq_true_eq]
  constructor
  · rintro ⟨u,v,uv,key,good⟩
    obtain ⟨rfl,rfl⟩ := edgeIndex_injective uv order key
    exact good
  · intro good
    exact ⟨i,j,order,rfl,good⟩

def containsClique {n : Nat} (k : Nat) (x : List Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : Nat) < (j : Nat) → x.getD (edgeIndex i j) false = true

theorem graphBits_clique {n k : Nat} (adj : Fin n → Fin n → Prop) :
    containsClique (n := n) k (graphBits adj) ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → adj i j := by
  constructor <;> rintro ⟨S,card,edges⟩ <;> refine ⟨S,card,?_⟩ <;> intro i hi j hj order
  · exact (graphBits_read adj order).mp (edges i hi j hj order)
  · exact (graphBits_read adj order).mpr (edges i hi j hj order)


end CliquePacked

namespace CliqueColored

def joined (loc : Fin k × Fin m → Fin n)
    (R : Fin k × Fin m → Fin k × Fin m → Prop) (u v : Fin n) :=
  ∃ p q, loc p=u ∧ loc q=v ∧ p.1≠q.1 ∧ R p q

theorem transversal (k m n : ℕ) (hk : 2≤k) (loc : Fin k × Fin m → Fin n)
    (inj : Function.Injective loc) (R : Fin k × Fin m → Fin k × Fin m → Prop)
    (sym : ∀ p q, R p q → R q p) :
    (∃ S : Finset (Fin n), S.card=k ∧ ∀ u∈S, ∀ v∈S, u.val<v.val → joined loc R u v) ↔
    ∃ f : Fin k → Fin m, ∀ c d, c≠d → R (c,f c) (d,f d) := by
  classical
  constructor
  · rintro ⟨S,sc,cl⟩
    have edge {u v : Fin n} (hu : u∈S) (hv : v∈S) (ne : u≠v) : joined loc R u v := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with uv|vu
      · exact cl u hu v hv uv
      · obtain ⟨a,b,ha,hb,nn,rr⟩ := cl v hv u hu vu
        exact ⟨b,a,hb,ha,nn.symm,sym _ _ rr⟩
    have seen (v : S) : ∃ p, loc p=v.val := by
      obtain ⟨w,hw,ne⟩ := Finset.exists_mem_ne (show 1<S.card by omega) v.val
      obtain ⟨p,_,hp,_⟩ := edge v.property hw ne.symm
      exact ⟨p,hp⟩
    let pick := fun v : S => (seen v).choose
    have read (v : S) : loc (pick v)=v.val := (seen v).choose_spec
    have diff {v w : S} (ne : v≠w) : (pick v).1≠(pick w).1 ∧ R (pick v) (pick w) := by
      obtain ⟨a,b,ha,hb,nn,rr⟩ := edge v.property w.property (fun eq => ne (Subtype.ext eq))
      have ea : a=pick v := inj (ha.trans (read v).symm)
      have eb : b=pick w := inj (hb.trans (read w).symm)
      subst a; subst b
      exact ⟨nn,rr⟩
    let col := fun v : S => (pick v).1
    have ci : Function.Injective col := fun v w eq => by
      by_contra h; exact (diff h).1 eq
    have onto (c : Fin k) : ∃ v, col v=c := by
      have fill : Finset.univ.image col = Finset.univ := Finset.eq_of_subset_of_card_le
        (Finset.subset_univ _) (by rw [Finset.card_image_of_injective _ ci]; simp [sc])
      have hc : c∈Finset.univ.image col := by rw [fill]; simp
      obtain ⟨v,_,eq⟩ := Finset.mem_image.mp hc
      exact ⟨v,eq⟩
    choose lift right using onto
    let f := fun c => (pick (lift c)).2
    have id' (c) : pick (lift c)=(c,f c) := Prod.ext (right c) rfl
    refine ⟨f,fun c d ne => ?_⟩
    have nn : lift c≠lift d := fun eq => ne ((right c).symm.trans ((congrArg col eq).trans (right d)))
    simpa only [id'] using (diff nn).2
  · rintro ⟨f,sol⟩
    let v := fun c => loc (c,f c)
    have vi : Function.Injective v := fun c d eq => congrArg Prod.fst (inj eq)
    refine ⟨Finset.univ.image v,by rw [Finset.card_image_of_injective _ vi]; simp,?_⟩
    intro u hu w hw lt
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hw
    have ne : c≠d := by intro eq; subst d; exact (Nat.lt_irrefl _ lt)
    exact ⟨(c,f c),(d,f d),rfl,rfl,ne,sol c d ne⟩

end CliqueColored

namespace CliqueFloor

theorem lower (n k : ℕ) (hk : 3≤k) (large : (k+1)*k ≤ n) :
    (n:ℝ)^((k:ℝ)/10) ≤ ((n/k:ℕ):ℝ)^((k:ℝ)/5) := by
  let m := n/k
  have kp : 0<k := by omega
  have enough : k+1≤m := (Nat.le_div_iff_mul_le kp).mpr large
  have rem := Nat.mod_lt n kp
  have div := Nat.mod_add_div n k
  change n%k+k*m=n at div
  have sm : n≤m*m := calc
    n ≤ k*m+m := by omega
    _ = (k+1)*m := by ring
    _ ≤ m*m := Nat.mul_le_mul_right m enough
  have rp : (0:ℝ)<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  calc (n:ℝ)^((k:ℝ)/10) ≤ ((m:ℝ)*(m:ℝ))^((k:ℝ)/10) :=
         Real.rpow_le_rpow (by positivity) (by exact_mod_cast sm) (by positivity)
       _ = (m:ℝ)^((k:ℝ)/5) := by
         rw [Real.mul_rpow rp.le rp.le,←Real.rpow_add rp]
         congr 1; ring

theorem eventual (k : ℕ) (hk : 3≤k) (cost : ℕ→ℝ) (m0 : ℕ)
    (colored : ∀ n, m0≤n/k → ((n/k:ℕ):ℝ)^((k:ℝ)/5)≤cost n) :
    ∃ n0, ∀ n : ℕ, n0≤n → (n:ℝ)^(((1:ℝ)/10)*(k:ℝ))≤cost n := by
  refine ⟨max ((k+1)*k) (m0*k),fun n hn => ?_⟩
  have low := lower n k hk ((le_max_left _ _).trans hn)
  have h := colored n ((Nat.le_div_iff_mul_le (by omega : 0<k)).mpr ((le_max_right _ _).trans hn))
  rw [show (1:ℝ)/10*k=(k:ℝ)/10 by ring]
  exact low.trans h

end CliqueFloor

namespace CliquePacked
open PEqualNP.CircuitLowerBounds

def gridTests (n k m : ℕ) (C : Circuit) :=
  ∀ (loc : Fin k × Fin m → Fin n), Function.Injective loc →
    ∀ R : Fin k × Fin m → Fin k × Fin m → Prop, (∀ p q, R p q → R q p) →
      let x := graphBits (CliqueColored.joined loc R)
      C.eval (x ++ x.map (fun b => !b))=true ↔ ∃ f : Fin k → Fin m,
        ∀ c d, c≠d → R (c,f c) (d,f d)

theorem allGrids (n k m : ℕ) (C : Circuit) (hk : 2≤k)
    (spec : ∀ x : List Bool, x.length=n.choose 2 →
       (C.eval (x ++ x.map (fun b => !b))=true ↔ containsClique (n:=n) k x)) :
    gridTests n k m C := by
  intro loc inj R sym
  exact (spec _ (graphBits_length _)).trans
    ((graphBits_clique _).trans (CliqueColored.transversal k m n hk loc inj R sym))

def Gates (C : Circuit) := ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or

theorem fromColored (colored : ∀ d k : ℕ, 3≤k → ∃ m0 : ℕ, ∀ (n : ℕ) (C : Circuit),
     m0≤n/k → Gates C → C.depth (2*n.choose 2)≤d → gridTests n k (n/k) C →
       ((n/k:ℕ):ℝ)^((k:ℝ)/5)≤(C.size:ℝ)) :
  ∃ c : ℝ, 0<c ∧ ∀ (d k : ℕ), 3≤k → ∃ n0 : ℕ,
    ∀ (n : ℕ) (C : Circuit), n0≤n → Gates C → C.depth (2*n.choose 2)≤d →
      (∀ x : List Bool, x.length=n.choose 2 →
        (C.eval (x ++ x.map (fun b => !b))=true ↔ ∃ S : Finset (Fin n),
          S.card=k ∧ ∀ i∈S, ∀ j∈S, i.val<j.val →
           x.getD (j.val*(j.val-1)/2+i.val) false=true)) →
      (n:ℝ)^(c*(k:ℝ))≤(C.size:ℝ) := by
  refine ⟨1/10,by norm_num,?_⟩
  intro d k hk
  obtain ⟨m0,lb⟩ := colored d k hk
  refine ⟨max ((k+1)*k) (m0*k),?_⟩
  intro n C hn ao dep exact'
  have floor := CliqueFloor.lower n k hk ((le_max_left _ _).trans hn)
  have nice := allGrids n k (n/k) C (by omega) exact'
  have bound := lb n C ((Nat.le_div_iff_mul_le (by omega : 0<k)).mpr
    ((le_max_right _ _).trans hn)) ao dep nice
  rw [show (1:ℝ)/10*k=(k:ℝ)/10 by ring]
  exact floor.trans bound

end CliquePacked

namespace CliquePattern

def pairs (U : Finset (Fin n)) := (U ×ˢ U).filter fun p => p.1<p.2

theorem completeCount (U : Finset (Fin n)) : 2*(pairs U).card+U.card=U.card*U.card := by
  classical
  let E := pairs U
  let F := E.image Prod.swap
  let D := U.image (fun x => (x,x))
  have ecard : F.card=E.card := Finset.card_image_of_injective _ (fun p q h => by
    have hh := congrArg Prod.swap h; simpa only [Prod.swap_swap] using hh)
  have dcard : D.card=U.card := Finset.card_image_of_injective _ (fun p q h => congrArg Prod.fst h)
  have memE (p : Fin n × Fin n) : p∈E ↔ p.1∈U ∧ p.2∈U ∧ p.1<p.2 := by
    simp [E,pairs,Finset.mem_product,and_assoc]
  have memF (p : Fin n × Fin n) : p∈F ↔ p.1∈U ∧ p.2∈U ∧ p.2<p.1 := by
    constructor
    · rintro h; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      have hh := (memE q).mp hq; exact ⟨hh.2.1,hh.1,hh.2.2⟩
    · rintro ⟨h1,h2,h3⟩
      exact Finset.mem_image.mpr ⟨p.swap,(memE _).mpr ⟨h2,h1,h3⟩,rfl⟩
  have memD (p : Fin n × Fin n) : p∈D ↔ p.1∈U ∧ p.1=p.2 := by
    constructor
    · rintro h; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h; exact ⟨hu,rfl⟩
    · rintro ⟨hu,eq⟩; exact Finset.mem_image.mpr ⟨p.1,hu,Prod.ext rfl eq⟩
  have eDis : Disjoint E F := Finset.disjoint_left.mpr (fun p a b =>
    (not_lt_of_ge (le_of_lt ((memE p).mp a).2.2)) ((memF p).mp b).2.2)
  have dDis : Disjoint (E∪F) D := by
    apply Finset.disjoint_left.mpr; intro p h hd
    have e := ((memD p).mp hd).2
    rcases Finset.mem_union.mp h with he|hf
    · exact (ne_of_lt ((memE p).mp he).2.2) e
    · exact (ne_of_lt ((memF p).mp hf).2.2) e.symm
  have all : (E∪F)∪D = U ×ˢ U := by
    ext p
    simp only [Finset.mem_union,Finset.mem_product,memE,memF,memD]
    rcases lt_trichotomy p.1 p.2 with h|h|h <;> grind
  have h := congrArg Finset.card all
  rw [Finset.card_union_of_disjoint dDis,Finset.card_union_of_disjoint eDis,ecard,dcard,
    Finset.card_product] at h
  change 2*E.card+U.card=_
  omega

theorem threshold (U : Finset (Fin k)) (E : Finset (Fin k × Fin k)) (sub : E⊆pairs U) :
    2*(E.card:ℤ)≤((k:ℤ)-1)*U.card := by
  have bound := Finset.card_le_card sub
  have count := completeCount U
  have sz : U.card≤k := by simpa using Finset.card_le_univ U
  have bh : (E.card:ℤ)≤(pairs U).card := by exact_mod_cast bound
  have ch : 2*((pairs U).card:ℤ)+U.card=U.card*U.card := by exact_mod_cast count
  have sh : (U.card:ℤ)≤k := by exact_mod_cast sz
  nlinarith [mul_nonneg (sub_nonneg.mpr sh) (show 0≤(U.card:ℤ) by positivity)]

theorem medium (V : ℕ → Finset (Fin k)) (root : ℕ) (hk : 3≤k)
    (rules : ∀ i≤root, (V i).card≤2 ∨ ∃ a < i, ∃ b < i, V i=V a∪V b)
    (full : (V root).card=k) :
    ∃ j≤root, k≤3*(V j).card ∧ 3*(V j).card≤2*k := by
  have go : ∀ i, i≤root → k≤3*(V i).card → ∃ j ≤ i, k≤3*(V j).card ∧ 3*(V j).card≤2*k := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi hit
      by_cases small : 3*(V i).card≤2*k
      · exact ⟨i,le_rfl,hit,small⟩
      rcases rules i hi with base|⟨a,ha,b,hb,eq⟩
      · omega
      have total := Finset.card_union_le (V a) (V b)
      rw [←eq] at total
      by_cases left : k≤3*(V a).card
      · obtain ⟨j,hj,hh⟩ := ih a ha (ha.le.trans hi) left
        exact ⟨j,hj.trans ha.le,hh⟩
      · obtain ⟨j,hj,hh⟩ := ih b hb (hb.le.trans hi) (by omega)
        exact ⟨j,hj.trans hb.le,hh⟩
  exact go root le_rfl (by omega)

theorem linearDeficit (V : ℕ → Finset (Fin k)) (E : ℕ → Finset (Fin k × Fin k))
    (root : ℕ) (hk : 3≤k) (valid : ∀ i≤root, E i⊆pairs (V i))
    (rules : ∀ i≤root, (V i).card≤2 ∨ ∃ a < i, ∃ b < i, V i=V a∪V b)
    (full : (V root).card=k) : ∃ j≤root,
      2*(k:ℤ)^2+18*(E j).card ≤ 9*((k:ℤ)-1)*(V j).card := by
  obtain ⟨j,hj,h1,h2⟩ := medium V root hk rules full
  refine ⟨j,hj,?_⟩
  have size : (k:ℤ)≤3*(V j).card := by exact_mod_cast h1
  have size' : 3*((V j).card:ℤ)≤2*k := by exact_mod_cast h2
  have cnt := completeCount (V j)
  have dom := Finset.card_le_card (valid j hj)
  have b : (E j).card ≤ (pairs (V j)).card := dom
  have b' : ((E j).card:ℤ)≤(pairs (V j)).card := by exact_mod_cast b
  have c : 2*((pairs (V j)).card:ℤ)+(V j).card=(V j).card*(V j).card := by exact_mod_cast cnt
  nlinarith [mul_nonneg (sub_nonneg.mpr size) (sub_nonneg.mpr size')]

end CliquePattern

namespace CliquePattern

theorem edgeBudget (U V : Finset (Fin k)) (E : Finset (Fin k × Fin k))
    (valid : E⊆pairs U∪pairs V) :
    2*(E.card:ℤ)+(U∪V).card +
      2*(((U∪V).card:ℤ)-U.card)*(((U∪V).card:ℤ)-V.card) ≤ ((U∪V).card:ℤ)^2 := by
  have meet : pairs U ∩ pairs V=pairs (U∩V) := by
    ext p
    simp only [pairs,Finset.mem_inter,Finset.mem_filter,Finset.mem_product]
    tauto
  have h1 := Finset.card_union_add_card_inter U V
  have h2 := Finset.card_union_add_card_inter (pairs U) (pairs V)
  rw [meet] at h2
  have v : (E.card:ℤ)≤(pairs U∪pairs V).card := by exact_mod_cast Finset.card_le_card valid
  have vertices : ((U∪V).card:ℤ)+(U∩V).card=U.card+V.card := by exact_mod_cast h1
  have edges : ((pairs U∪pairs V).card:ℤ)+(pairs (U∩V)).card=(pairs U).card+(pairs V).card := by exact_mod_cast h2
  have counts (W : Finset (Fin k)) :
      2*((pairs W).card:ℤ)+W.card=W.card*W.card := by exact_mod_cast completeCount W
  have inter : ((U∩V).card:ℤ)=U.card+V.card-(U∪V).card := by linarith
  have hi := counts (U∩V)
  rw [inter] at hi
  nlinarith [counts U,counts V]

theorem price (k r t a b e : ℤ) (hr : 2*r≤k+4) (ht : r≤t) (ha : a<r) (hb : b<r)
    (bound : 2*e+t+2*(t-a)*(t-b)≤t^2) : r*(k-r)+2+2*e≤(k-1)*t := by
  have h1 : t-r+1 ≤ t-a := by omega
  have h2 : t-r+1 ≤ t-b := by omega
  have sm := mul_le_mul h1 h2 (by omega : 0≤t-r+1) (by omega : 0≤t-a)
  have poly := mul_nonneg (sub_nonneg.mpr ht) (show 0≤(t-r)+(k-2*r+4) by omega)
  nlinarith

theorem middleUnion (k root r : ℕ) (hk : 3≤r) (rr : r≤k)
    (V : ℕ → Finset (Fin k)) (E : ℕ → Finset (Fin k × Fin k))
    (rules : ∀ i≤root, (V i).card≤2 ∨
      ∃ a < i, ∃ b < i, V i=V a∪V b ∧ E i⊆E a∪E b) (full : (V root).card=k) :
    ∃ i≤root, ∃ a < i, ∃ b < i, r≤(V i).card ∧ (V a).card<r ∧ (V b).card<r ∧
      V i=V a∪V b ∧ E i⊆E a∪E b := by
  classical
  let pred := fun i => i≤root ∧ r≤(V i).card
  have ex : ∃ i,pred i := ⟨root,le_rfl,by simpa only [full] using rr⟩
  have here := Nat.find_spec ex
  change Nat.find ex≤root ∧ r≤(V (Nat.find ex)).card at here
  have old {i} (before : i<Nat.find ex) : (V i).card<r := by
    by_contra! large
    exact Nat.find_min ex before ⟨before.le.trans here.1,large⟩
  rcases rules _ here.1 with h|⟨a,ha,b,hb,v,e⟩
  · omega
  · exact ⟨_,here.1,a,ha,b,hb,here.2,old ha,old hb,v,e⟩

theorem sharpLinear (V : ℕ → Finset (Fin k)) (E : ℕ → Finset (Fin k × Fin k))
    (root r : ℕ) (lo : 3≤r) (near : 2*r≤k+4) (rr : r≤k)
    (valid : ∀ i≤root, E i⊆pairs (V i))
    (rules : ∀ i≤root, (V i).card≤2 ∨
      ∃ a < i, ∃ b < i, V i=V a∪V b ∧ E i⊆E a∪E b)
    (full : (V root).card=k) : ∃ i≤root,
      (r:ℤ)*(k-r)+2+2*(E i).card ≤ ((k:ℤ)-1)*(V i).card := by
  obtain ⟨i,hi,a,ha,b,hb,t,sa,sb,eq,sub⟩ := middleUnion k root r lo rr V E rules full
  have cap := edgeBudget (V a) (V b) (E i) (sub.trans
    (Finset.union_subset_union (valid a (ha.le.trans hi)) (valid b (hb.le.trans hi))))
  rw [←eq] at cap
  refine ⟨i,hi,price k r _ _ _ _ ?_ ?_ ?_ ?_ cap⟩
  · exact_mod_cast near
  · exact_mod_cast t
  · exact_mod_cast sa
  · exact_mod_cast sb

end CliquePattern


namespace CliqueSensitivity

variable {α : Type*} [DecidableEq α]

noncomputable def support (f : Finset α → Bool) (H : Finset α) : Finset α := by
  classical
  exact H.filter fun e => ∃ X⊆H, e∈X ∧ f X≠f (X.erase e)

theorem inside (f : Finset α → Bool) (H : Finset α) : support f H⊆H :=
  Finset.filter_subset _ _

theorem trim (f : Finset α → Bool) (X H : Finset α) (sub : X⊆H) :
    f X=f (X∩support f H) := by
  classical
  let D := support f H
  suffices aux : ∀ m, ∀ X : Finset α, X.card=m → X⊆H → f X=f (X∩D) by
    exact aux _ X rfl sub
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T sz hT
    by_cases ds : T⊆D
    · rw [Finset.inter_eq_left.mpr ds]
    obtain ⟨e,he,hD⟩ := Finset.not_subset.mp ds
    have val : f T=f (T.erase e) := by
      by_contra ne
      exact hD (Finset.mem_filter.mpr ⟨hT he,T,hT,he,ne⟩)
    have cut : T.erase e∩D=T∩D := by
      ext z
      simp only [Finset.mem_inter,Finset.mem_erase]
      constructor
      · exact fun h => ⟨h.1.2,h.2⟩
      · exact fun h => ⟨⟨fun eq => hD (eq ▸ h.2),h.1⟩,h.2⟩
    have lt : (T.erase e).card<m := by
      have h0 := Finset.card_erase_of_mem he
      have h1 := Finset.card_pos.mpr ⟨_,he⟩
      omega
    exact val.trans ((ih _ lt _ rfl ((Finset.erase_subset _ _).trans hT)).trans (congrArg f cut))

theorem self (f : Finset α → Bool) (H : Finset α) : support f (support f H)=support f H := by
  classical
  let D := support f H
  apply Finset.Subset.antisymm (inside _ _)
  intro e he
  obtain ⟨_,X,hX,ex,diff⟩ := Finset.mem_filter.mp he
  have inter : (X∩D).erase e=X.erase e∩D := by
    ext z; simp only [Finset.mem_inter,Finset.mem_erase]; tauto
  apply Finset.mem_filter.mpr
  refine ⟨he,X∩D,Finset.inter_subset_right,Finset.mem_inter.mpr ⟨ex,he⟩,?_⟩
  intro same
  have te := trim f (X.erase e) H ((Finset.erase_subset _ _).trans hX)
  exact diff ((trim f X H hX).trans (same.trans ((congrArg f inter).trans te.symm)))

theorem gate (f g : Finset α → Bool) (op : Bool → Bool → Bool) (H : Finset α) :
    support (fun X => op (f X) (g X)) H ⊆ support f H ∪ support g H := by
  classical
  intro e he
  obtain ⟨eh,X,hX,ex,ne⟩ := Finset.mem_filter.mp he
  by_cases h : f X=f (X.erase e)
  · apply Finset.mem_union_right; apply Finset.mem_filter.mpr
    exact ⟨eh,X,hX,ex,fun eq => ne (congrArg₂ op h eq)⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨eh,X,hX,ex,h⟩)

inductive Assembly (good : Finset α → Prop) : Finset α → Prop where
  | leaf {S} : S.card≤1 → good S → Assembly good S
  | join {A B} : Assembly good A → Assembly good B → good (A∪B) → Assembly good (A∪B)

theorem fromCircuit (F : ℕ → Finset α → Bool) (root : ℕ)
    (rules : ∀ j≤root, (∀ H : Finset α, (support (F j) H).card≤1) ∨
      ∃ a<j, ∃ b<j, ∃ op : Bool → Bool → Bool, F j=fun X => op (F a X) (F b X)) :
    ∀ H : Finset α, support (F root) H=H →
      Assembly (fun S => S⊆H ∧ ∃ j≤root, support (F j) S=S) H := by
  classical
  intro H sens
  let G := fun S => S⊆H ∧ ∃ j≤root, support (F j) S=S
  have go : ∀ j, j≤root → ∀ T, T⊆H → Assembly G (support (F j) T) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro jr T tH
      let S := support (F j) T
      have prop : G S := ⟨(inside _ _).trans tH,j,jr,self _ _⟩
      rcases rules j jr with atom|⟨a,aj,b,bj,op,rule⟩
      · exact Assembly.leaf (atom T) prop
      · have incl : S⊆support (F a) S∪support (F b) S := by
          have restrict : support (F j) S⊆support (F a) S∪support (F b) S := by
            conv_lhs => rw [rule]
            exact gate _ _ _ _
          rwa [show support (F j) S=S from self _ _] at restrict
        have eq : support (F a) S∪support (F b) S=S :=
          Finset.Subset.antisymm (Finset.union_subset (inside _ _) (inside _ _)) incl
        have made := Assembly.join (ih a aj (aj.le.trans jr) S prop.1)
                    (ih b bj (bj.le.trans jr) S prop.1) (eq.symm ▸ prop)
        rw [eq] at made
        exact made
  have result := go root le_rfl H (Finset.Subset.rfl)
  rw [sens] at result
  exact result

end CliqueSensitivity


namespace CliqueSensitivity

open CliquePattern

def verts (E : Finset (Fin k × Fin k)) := E.image Prod.fst ∪ E.image Prod.snd

theorem verts_union (A B : Finset (Fin k × Fin k)) : verts (A∪B)=verts A∪verts B := by
  simp [verts,Finset.image_union,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm]

theorem validVerts {E : Finset (Fin k × Fin k)} (ord : ∀ p∈E, p.1<p.2) : E⊆pairs (verts E) := by
  intro p hp
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)⟩,ord p hp⟩

theorem sensitivePrice {k r : ℕ} (lo : 3≤r) (near : 2*r≤k+4)
    (good : Finset (Fin k × Fin k) → Prop) {E : Finset (Fin k × Fin k)} (w : Assembly good E)
    (ord : ∀ p∈E, p.1<p.2) (large : r≤(verts E).card) :
    ∃ Q, good Q ∧ (r:ℤ)*(k-r)+2+2*Q.card ≤ ((k:ℤ)-1)*(verts Q).card := by
  induction w with
  | @leaf S s g =>
    have h1 := Finset.card_union_le (S.image Prod.fst) (S.image Prod.snd)
    have h2 : (S.image Prod.fst).card≤S.card := Finset.card_image_le
    have h3 : (S.image Prod.snd).card≤S.card := Finset.card_image_le
    change r≤(S.image Prod.fst ∪ S.image Prod.snd).card at large
    omega
  | @join A B wa wb g ia ib =>
    have oa : ∀ p∈A, p.1<p.2 := fun p hp => ord p (Finset.mem_union_left _ hp)
    have ob : ∀ p∈B, p.1<p.2 := fun p hp => ord p (Finset.mem_union_right _ hp)
    by_cases ha : r≤(verts A).card
    · exact ia oa ha
    by_cases hb : r≤(verts B).card
    · exact ib ob hb
    have bound := edgeBudget (verts A) (verts B) (A∪B)
      (Finset.union_subset_union (validVerts oa) (validVerts ob))
    rw [←verts_union] at bound
    refine ⟨A∪B,g,price k r _ _ _ _ ?_ ?_ ?_ ?_ bound⟩
    · exact_mod_cast near
    · exact_mod_cast large
    · exact_mod_cast Nat.lt_of_not_ge ha
    · exact_mod_cast Nat.lt_of_not_ge hb

/-- The expensive subpattern comes with an actual named subfunction that is
sensitive to its full edge set. -/
theorem gateWitness {k r : ℕ} (lo : 3≤r) (near : 2*r≤k+4)
    (F : ℕ → Finset (Fin k × Fin k) → Bool) (root : ℕ)
    (rules : ∀ j≤root, (∀ H, (support (F j) H).card≤1) ∨
      ∃ a<j, ∃ b<j, ∃ op : Bool → Bool → Bool,F j=fun X => op (F a X) (F b X))
    (P : Finset (Fin k × Fin k)) (ord : ∀ p∈P,p.1<p.2) (large : r≤(verts P).card)
    (sensitive : support (F root) P=P) : ∃ Q⊆P, ∃ j≤root, support (F j) Q=Q ∧
      (r:ℤ)*(k-r)+2+2*Q.card ≤ ((k:ℤ)-1)*(verts Q).card := by
  obtain ⟨Q,⟨sub,j,hj,h⟩,expensive⟩ := sensitivePrice lo near _ (fromCircuit F root rules P sensitive) ord large
  exact ⟨Q,sub,j,hj,h,expensive⟩

theorem sensitivePriceLarge {k r : ℕ} (lo : 3≤r) (near : 2*r≤k+4)
    (good : Finset (Fin k × Fin k) → Prop) {E : Finset (Fin k × Fin k)} (w : Assembly good E)
    (ord : ∀ p∈E, p.1<p.2) (large : r≤(verts E).card) :
    ∃ Q, good Q ∧ r≤(verts Q).card ∧ (r:ℤ)*(k-r)+2+2*Q.card ≤ ((k:ℤ)-1)*(verts Q).card := by
  induction w with
  | @leaf S s g =>
    have h1 := Finset.card_union_le (S.image Prod.fst) (S.image Prod.snd)
    have h2 : (S.image Prod.fst).card≤S.card := Finset.card_image_le
    have h3 : (S.image Prod.snd).card≤S.card := Finset.card_image_le
    change r≤(S.image Prod.fst ∪ S.image Prod.snd).card at large
    omega
  | @join A B wa wb g ia ib =>
    have oa : ∀ p∈A, p.1<p.2 := fun p hp => ord p (Finset.mem_union_left _ hp)
    have ob : ∀ p∈B, p.1<p.2 := fun p hp => ord p (Finset.mem_union_right _ hp)
    by_cases ha : r≤(verts A).card
    · exact ia oa ha
    by_cases hb : r≤(verts B).card
    · exact ib ob hb
    have bound := edgeBudget (verts A) (verts B) (A∪B)
      (Finset.union_subset_union (validVerts oa) (validVerts ob))
    rw [←verts_union] at bound
    refine ⟨A∪B,g,large,price k r _ _ _ _ ?_ ?_ ?_ ?_ bound⟩
    · exact_mod_cast near
    · exact_mod_cast large
    · exact_mod_cast Nat.lt_of_not_ge ha
    · exact_mod_cast Nat.lt_of_not_ge hb

/-- The expensive subpattern comes with an actual named subfunction that is
sensitive to its full edge set. -/
theorem gateWitnessLarge {k r : ℕ} (lo : 3≤r) (near : 2*r≤k+4)
    (F : ℕ → Finset (Fin k × Fin k) → Bool) (root : ℕ)
    (rules : ∀ j≤root, (∀ H, (support (F j) H).card≤1) ∨
      ∃ a<j, ∃ b<j, ∃ op : Bool → Bool → Bool,F j=fun X => op (F a X) (F b X))
    (P : Finset (Fin k × Fin k)) (ord : ∀ p∈P,p.1<p.2) (large : r≤(verts P).card)
    (sensitive : support (F root) P=P) : ∃ Q⊆P, ∃ j≤root, support (F j) Q=Q ∧
      r≤(verts Q).card ∧ (r:ℤ)*(k-r)+2+2*Q.card ≤ ((k:ℤ)-1)*(verts Q).card := by
  obtain ⟨Q,⟨sub,j,hj,h⟩,largeQ,expensive⟩ := sensitivePriceLarge lo near _ (fromCircuit F root rules P sensitive) ord large
  exact ⟨Q,sub,j,hj,h,largeQ,expensive⟩

end CliqueSensitivity

namespace CliquePaidWitness
open CliquePattern CliqueSensitivity
variable {α : Type} [DecidableEq α]

theorem support_clean (f : Finset α → Bool) (P : Finset α)
    (clean : ∀ H⊆P, f H=true ↔ H=P) : support f P=P := by
  classical
  apply Finset.Subset.antisymm (inside f P)
  intro e he
  apply Finset.mem_filter.mpr
  refine ⟨he,P,Finset.Subset.rfl,he,?_⟩
  have one := (clean P Finset.Subset.rfl).2 rfl
  intro same
  have other := (clean (P.erase e) (Finset.erase_subset e P)).1 (same.symm.trans one)
  exact Finset.notMem_erase e P (by rw [other]; exact he)

theorem support_point (f : Finset α → Bool) (e : α)
    (only : ∀ H i, i≠e → f H=f (H.erase i)) (H : Finset α) : (support f H).card≤1 := by
  have sub : support f H⊆{e} := by
    intro i hi
    obtain ⟨_,X,_,_,diff⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_singleton.mpr (by by_contra ne; exact diff (only X i ne))
  simpa using Finset.card_le_card sub

variable {k : Nat} {X : Type}
/-- A member is a gate function on the unrestricted input X. The same functions can be
queried for every background and embedding, so the bank is fixed before sampling. -/
theorem extract (r : Nat) (lo : 3≤r) (near : 2*r≤k+4)
    (G : Nat → X → Bool) (root : Nat) (enc : Finset (Fin k × Fin k) → X)
    (P : Finset (Fin k × Fin k)) (ord : ∀ e∈P,e.1<e.2) (many : r≤(verts P).card)
    (atomOrMerge : ∀ j≤root,
      (∃ e, ∀ H i, i≠e → G j (enc H)=G j (enc (H.erase i))) ∨
      ∃ a<j, ∃ b<j, ∃ op : Bool → Bool → Bool, ∀ v, G j v=op (G a v) (G b v))
    (clean : ∀ H⊆P,G root (enc H)=true ↔ H=P) :
    ∃ Q⊆P, ∃ j≤root, support (fun H => G j (enc H)) Q=Q ∧
      r≤(verts Q).card ∧ (r:ℤ)*(k-r)+2+2*Q.card ≤ ((k:ℤ)-1)*(verts Q).card := by
  apply gateWitnessLarge lo near (fun j H => G j (enc H)) root _ P ord many (support_clean _ P clean)
  intro j hj
  rcases atomOrMerge j hj with ⟨e,one⟩|⟨a,aj,b,bj,op,rule⟩
  · exact Or.inl (support_point _ e one)
  · exact Or.inr ⟨a,aj,b,bj,op,funext (fun H => rule (enc H))⟩

end CliquePaidWitness

namespace CliquePaidFanin
open PEqualNP.CircuitLowerBounds
abbrev Signal (X : Type) := X → Bool
def sample (w : List (Signal X)) (i : Nat) : Signal X := w.getD i (fun _ => false)
def value (b : Bool) (w : List (Signal X)) (s : List Nat) : Signal X :=
  fun x => if b then s.all (fun i => sample w i x) else s.any (fun i => sample w i x)
def combine (b : Bool) (f g : Signal X) : Signal X :=
  fun x => if b then f x && g x else f x || g x
def clipped (L : Nat) (s : List Nat) := s.map (min L)
noncomputable def distinct (L : Nat) (s : List Nat) := (clipped L s).toFinset.toList

theorem clip_read (w : List (Signal X)) (i : Nat) : sample w (min w.length i)=sample w i := by
  by_cases ok : i<w.length
  · rw [Nat.min_eq_right (by omega)]
  · rw [Nat.min_eq_left (by omega)]
    have absent : w[i]? = none := List.getElem?_eq_none (Nat.le_of_not_gt ok)
    simp [sample,List.getD_eq_getElem?_getD,absent]

theorem distinct_len (s : List Nat) : (distinct L s).length≤L+1 := by
  have sub : (clipped L s).toFinset⊆Finset.range (L+1) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_left _ _))
  simpa [distinct] using Finset.card_le_card sub

theorem distinct_value (b : Bool) (w : List (Signal X)) (s : List Nat) :
    value b w (distinct w.length s)=value b w s := by
  funext x
  cases b <;> rw [Bool.eq_iff_iff] <;>
    simp [value,distinct,clipped,List.any_eq_true,List.all_eq_true,clip_read]

theorem cons_value (b : Bool) (w : List (Signal X)) (i : Nat) (s : List Nat) :
    value b w (i::s)=combine b (sample w i) (value b w s) := by
  funext x; cases b <;> rfl

def stages (b : Bool) (w : List (Signal X)) : List Nat → List (Signal X)
  | [] => []
  | i::s => value b w (i::s)::stages b w s

@[simp] theorem length_stages (b : Bool) (w : List (Signal X)) (s : List Nat) :
    (stages b w s).length=s.length := by induction s with | nil => rfl | cons _ _ ih => simp [stages,ih]

/-- A witness is a labeled binary derivation using only functions from B and atoms from A. -/
inductive Built (A B : Signal X → Prop) : Signal X → Prop
  | leaf {f} : A f → B f → Built A B f
  | merge (b : Bool) {f g} : Built A B f → Built A B g → B (combine b f g) → Built A B (combine b f g)

theorem build_gate (b : Bool) (w : List (Signal X)) (s : List Nat)
    (A B : Signal X → Prop) (idBuilt : Built A B (fun _ => b))
    (inputs : ∀ i∈s,Built A B (sample w i)) (paid : ∀ f∈stages b w s,B f) :
    Built A B (value b w s) := by
  induction s with
  | nil => cases b <;> exact idBuilt
  | cons i s ih =>
    rw [cons_value]
    apply Built.merge
    · exact inputs i (by simp)
    · exact ih (fun j hj => inputs j (List.mem_cons_of_mem _ hj))
        (fun z hz => paid z (List.mem_cons_of_mem _ hz))
    · rw [←cons_value]
      exact paid _ (by simp [stages])

noncomputable def money (b : Bool) (w : List (Signal X)) (s : List Nat) :=
  stages b w (distinct w.length s)

theorem paid_width (b : Bool) (w : List (Signal X)) (s : List Nat) :
    (money b w s).length ≤ w.length+1 := by
  simpa [money] using distinct_len (L:=w.length) s

theorem build_wide (b : Bool) (w : List (Signal X)) (s : List Nat)
    (A B : Signal X → Prop) (idBuilt : Built A B (fun _ => b))
    (inputs : ∀ i,Built A B (sample w i)) (paid : ∀ f∈money b w s,B f) :
    Built A B (value b w s) := by
  rw [←distinct_value b w s]
  exact build_gate b w _ A B idBuilt (fun i _ => inputs i) paid

def realSlot (w : List (Signal X)) (g : Gate) : Signal X :=
  fun x => g.op.eval (g.inputs.map (fun i => sample w i x))
def isAnd : GateOp → Bool
  | .and => true
  | _ => false

theorem slot_value (w : List (Signal X)) (g : Gate) (ok : g.op=.and ∨ g.op=.or) :
    realSlot w g=value (isAnd g.op) w g.inputs := by
  funext x
  rcases ok with h|h <;> rw [Bool.eq_iff_iff] <;> simp [realSlot,value,h,isAnd,GateOp.eval,List.all_eq_true,List.any_eq_true]

def wires (w : List (Signal X)) : List Gate → List (Signal X)
  | [] => w
  | g::gs => wires (w++[realSlot w g]) gs
noncomputable def ledger (w : List (Signal X)) : List Gate → List (Signal X)
  | [] => []
  | g::gs => money (isAnd g.op) w g.inputs ++ ledger (w++[realSlot w g]) gs

theorem bound (w : List (Signal X)) (gs : List Gate) :
    (ledger w gs).length ≤ (w.length+gs.length+1)*gs.length := by
  induction gs generalizing w with
  | nil => simp [ledger]
  | cons g gs ih =>
    have a := paid_width (isAnd g.op) w g.inputs
    have b := ih (w++[realSlot w g])
    simp only [List.length_append,List.length_singleton] at b
    simp only [ledger,List.length_append,List.length_cons]
    calc
      _ ≤ (w.length+1)+(w.length+1+gs.length+1)*gs.length := Nat.add_le_add a b
      _ ≤ _ := by
        rw [Nat.mul_succ,show w.length+1+gs.length+1=w.length+(gs.length+1)+1 by omega]
        omega

theorem read_ok (w : List (Signal X)) (i : Nat) : sample w i∈(fun _ => false)::w := by
  by_cases h : i<w.length
  · simp [sample,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,List.getElem_mem]
  · have absent : w[i]? = none := List.getElem?_eq_none (Nat.le_of_not_gt h)
    simp [sample,List.getD_eq_getElem?_getD,absent]

theorem all_built (w : List (Signal X)) (gs : List Gate) (A B : Signal X → Prop)
    (idBuilt : ∀ b : Bool,Built A B (fun _ => b)) (raw : ∀ f∈w,Built A B f)
    (ops : ∀ g∈gs,g.op=.and ∨ g.op=.or) (paid : ∀ f∈ledger w gs,B f) :
    ∀ f∈wires w gs,Built A B f := by
  induction gs generalizing w with
  | nil => exact raw
  | cons g gs ih =>
    have next : Built A B (realSlot w g) := by
      rw [slot_value w g (ops g (by simp))]
      apply build_wide _ w g.inputs A B (idBuilt _)
      · intro i
        rcases List.mem_cons.mp (read_ok w i) with eq|h
        · rw [eq]; exact idBuilt false
        · exact raw _ h
      · intro f hf
        exact paid f (List.mem_append_left _ hf)
    apply ih (w++[realSlot w g])
    · intro f hf
      rcases List.mem_append.mp hf with h|h
      · exact raw f h
      · have eq := List.mem_singleton.mp h
        simpa only [eq] using next
    · exact fun h hh => ops h (List.mem_cons_of_mem _ hh)
    · exact fun f hf => paid f (List.mem_append_right _ hf)

end CliquePaidFanin


namespace CliquePaidFanin
open CliquePattern CliqueSensitivity PEqualNP.CircuitLowerBounds
variable {k : Nat} {X : Type}
abbrev Edges (k : Nat) := Finset (Fin k × Fin k)
def Good (bank : List (Signal X)) (enc : Edges k → X) (P S : Edges k) :=
  S⊆P ∧ ∃ f∈bank,support (fun H => f (enc H)) S=S

theorem builtAssembly (raw bank : List (Signal X)) (enc : Edges k → X) (P : Edges k)
    (atom : ∀ f∈raw, ∀ H, (support (fun Z => f (enc Z)) H).card≤1)
    {f : Signal X} (h : Built (·∈raw) (·∈bank) f) :
    ∀ H⊆P, Assembly (Good bank enc P) (support (fun Z => f (enc Z)) H) := by
  induction h with
  | @leaf f hf hb =>
    intro H hH
    exact Assembly.leaf (atom f hf H) ⟨(inside _ _).trans hH,f,hb,self _ _⟩
  | @merge b f g _ _ hb left right =>
    intro H hH
    let F := fun Z => combine b f g (enc Z)
    let S := support F H
    have cond : support F S=S := self _ _
    have low : S⊆P := (inside F H).trans hH
    have inclusion : S⊆support (fun Z => f (enc Z)) S ∪ support (fun Z => g (enc Z)) S := by
      conv_lhs => rw [←cond]
      exact gate (fun Z => f (enc Z)) (fun Z => g (enc Z))
         (fun a c => if b then a && c else a || c) S
    have mergeS : support (fun Z => f (enc Z)) S ∪ support (fun Z => g (enc Z)) S=S :=
      Finset.Subset.antisymm (Finset.union_subset (inside _ _) (inside _ _)) inclusion
    have point : Good bank enc P S := ⟨low,combine b f g,hb,cond⟩
    have ok := Assembly.join (left S low) (right S low) (mergeS.symm ▸ point)
    rwa [mergeS] at ok

theorem sample_at (w : List (Signal X)) (x : X) (i : Nat) :
    (w.map (fun f => f x)).getD i false=sample w i x := by
  induction w generalizing i with
  | nil => simp [sample,List.getD_eq_getElem?_getD]
  | cons f w ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem vals (w : List (Signal X)) (gs : List Gate) (x : X) :
    (wires w gs).map (fun f => f x) =
      gs.foldl (fun v g => v++[g.op.eval (g.inputs.map (fun i => v.getD i false))]) (w.map (fun f => f x)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (wires (w++[realSlot w g]) gs).map _ = _
    rw [ih]
    simp only [List.foldl_cons,List.map_append,List.map_cons,List.map_nil,realSlot,sample_at]

theorem eval_physical (w : List (Signal X)) (C : Circuit) (x : X) :
    C.eval (w.map (fun f => f x))=sample (wires w C.gates) C.output x := by
  rw [←sample_at,vals]
  rfl

def rawList (w : List (Signal X)) : List (Signal X) := (fun _ => false)::(fun _ => true)::w

theorem extracted {r : Nat} (lo : 3≤r) (near : 2*r≤k+4)
    (C : Circuit) (ops : ∀ g∈C.gates,g.op=.and ∨ g.op=.or)
    (w : List (Signal X)) (enc : Edges k → X) (P : Edges k)
    (ord : ∀ e∈P,e.1<e.2) (many : r≤(verts P).card)
    (atoms : ∀ f∈rawList w, ∀ H,(support (fun Z => f (enc Z)) H).card≤1)
    (clean : ∀ H⊆P,C.eval (w.map (fun f => f (enc H)))=true ↔ H=P) :
    ∃ Q⊆P, ∃ f∈ledger w C.gates,support (fun Z => f (enc Z)) Q=Q ∧
      r≤(verts Q).card ∧ (r:ℤ)*(k-r)+2+2*Q.card ≤ ((k:ℤ)-1)*(verts Q).card := by
  classical
  let A := rawList w
  let B := A++ledger w C.gates
  let F := sample (wires w C.gates) C.output
  have init (f : Signal X) (hf : f∈A) : Built (·∈A) (·∈B) f :=
    Built.leaf hf (List.mem_append_left _ hf)
  have const (b : Bool) : Built (·∈A) (·∈B) (fun _ => b) := by
    apply init
    cases b <;> simp [A,rawList]
  have all := all_built w C.gates (·∈A) (·∈B) const
    (fun f hf => init f (by simp [A,rawList,hf])) ops (fun f hf => List.mem_append_right _ hf)
  have finalBuilt : Built (·∈A) (·∈B) F := by
    rcases List.mem_cons.mp (read_ok (wires w C.gates) C.output) with eq|h
    · change Built (·∈A) (·∈B) (sample (wires w C.gates) C.output)
      rw [eq]; exact const false
    · exact all F h
  have root := builtAssembly A B enc P atoms finalBuilt P Finset.Subset.rfl
  have ful := CliquePaidWitness.support_clean (fun H => F (enc H)) P
    (fun H sub => by simpa only [F,←eval_physical] using clean H sub)
  rw [ful] at root
  obtain ⟨Q,⟨hQ,f,hf,sens⟩,large,price⟩ := sensitivePriceLarge lo near _ root ord many
  have paid : f∈ledger w C.gates := by
    rcases List.mem_append.mp hf with atom|ok
    · have tiny := atoms f atom Q
      rw [sens] at tiny
      have a : (Q.image Prod.fst).card≤Q.card := Finset.card_image_le
      have b : (Q.image Prod.snd).card≤Q.card := Finset.card_image_le
      have c := Finset.card_union_le (Q.image Prod.fst) (Q.image Prod.snd)
      change r≤(Q.image Prod.fst∪Q.image Prod.snd).card at large
      omega
    · exact ok
  exact ⟨Q,hQ,f,paid,sens,large,price⟩

end CliquePaidFanin
