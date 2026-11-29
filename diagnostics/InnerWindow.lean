import PEqualNP.Outside.L_meta_5670
import PEqualNP.MetaComplexity.Helpers.EdgeFnFinal

namespace PEqualNP.Outside.L_meta_9838.MaskEar
abbrev V := Fin 40
abbrev X := V → Bool
variable (E : V → V → Bool)
def edgeOn (s : Finset V) (x : X) :=
  ∃ a ∈ s, ∃ b ∈ s, E a b = true ∧ x a=true ∧ x b=true
instance instEdgeOnDec (s : Finset V) (x : X) : Decidable (edgeOn E s x) := by
  unfold edgeOn; infer_instance
def hit (s : Finset V) (x : X) : Bool := decide (edgeOn E s x)
def talks (s : Finset V) (p : V) (x : X) : Bool := decide (∃ b∈s,E p b=true ∧ x b=true)
variable (sym : ∀ a b, E a b = E b a) (irr : ∀ a, E a a=false)
include sym irr in
theorem grow (s : Finset V) (p : V) (x : X) :
    hit E (insert p s) x = (hit E s x || (x p && talks E s p x)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hit,edgeOn,talks,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨a,ha,b,hb,e,xa,xb⟩
    rcases Finset.mem_insert.mp ha with ap|oldA <;> rcases Finset.mem_insert.mp hb with bp|oldB
    · subst a; subst b; simp [irr] at e
    · subst a; exact Or.inr ⟨xa,b,oldB,e,xb⟩
    · subst b; exact Or.inr ⟨xb,a,oldA,(sym p a).trans e,xa⟩
    · exact Or.inl ⟨a,oldA,b,oldB,e,xa,xb⟩
  · rintro (⟨a,ha,b,hb,e,xa,xb⟩|⟨xp,b,hb,e,xb⟩)
    · exact ⟨a,Finset.mem_insert_of_mem ha,b,Finset.mem_insert_of_mem hb,e,xa,xb⟩
    · exact ⟨p,Finset.mem_insert_self _ _,b,Finset.mem_insert_of_mem hb,e,xp,xb⟩

theorem hit_congr {s : Finset V} {x y : X} (eq : ∀ v∈s, x v=y v) : hit E s x = hit E s y := by
  apply Bool.eq_iff_iff.mpr
  simp only [hit,edgeOn,decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,b,hb,e,xa,xb⟩
    exact ⟨a,ha,b,hb,e,(eq a ha).symm.trans xa,(eq b hb).symm.trans xb⟩
  · rintro ⟨a,ha,b,hb,e,ya,yb⟩
    exact ⟨a,ha,b,hb,e,(eq a ha).trans ya,(eq b hb).trans yb⟩

include sym irr in
theorem isolated (s : Finset V) (p : V) (away : ∀ b∈s,E p b=false) (x : X) :
    hit E (insert p s) x = hit E s x := by
  have silent : talks E s p x = false := by
    apply decide_eq_false
    rintro ⟨b,hb,e,_⟩
    rw [away b hb] at e
    contradiction
  simp [grow E sym irr s p x,silent]

include sym irr in
theorem earRestriction (s : Finset V) (p u : V) (pn : p∉s) (un : u∉s) (ne : p≠u)
    (away : ∀ b∈s,E p b=false) (b : Bool) (x : X) :
    hit E (insert u (insert p s)) (Function.update (Function.update x u false) p b) = hit E s x := by
  let z := Function.update (Function.update x u false) p b
  have uz : z u = false := by simp [z,Function.update_of_ne (Ne.symm ne)]
  change hit E (insert u (insert p s)) z = _
  rw [grow E sym irr,uz]
  simp only [Bool.false_and,Bool.or_false]
  rw [isolated E sym irr s p away]
  apply hit_congr
  intro v hv
  have vp : v≠p := fun e => pn (e ▸ hv)
  have vu : v≠u := fun e => un (e ▸ hv)
  simp [z,Function.update_of_ne vp,Function.update_of_ne vu]

open PEqualNP.MetaComplexity.EdgeFn
theorem innerWindow (sym : ∀ a b, E a b = E b a) (irr : ∀ a, E a a=false)
    (s D : Finset V) (inside : D ⊆ s)
    (guarded : ∀ y ∈ D, ∃ c ∈ D, E y c = true ∧ ∀ z ∈ s, E c z = true → z ∈ D)
    (y : V) (hy : y ∈ D) (x : X) (off : hit E s (zeroOn D x) = false) :
    ∃ x' : X, (∀ i, i ∉ D → x' i = x i) ∧ x' y = false ∧ hit E s x'=false ∧
      hit E s (Function.update x' y true)=true := by
  obtain ⟨c,hc,yc,fence⟩ := guarded y hy
  have ne : y ≠ c := by intro eq; subst c; rw [irr] at yc; contradiction
  let x' := Function.update (zeroOn D x) c true
  have low (i : V) (hi : i∈D) (ic : i≠c) : x' i = false := by
    simp [x', Function.update_of_ne ic, zeroOn, hi]
  refine ⟨x',?_,low y hy ne,?_,?_⟩
  · intro i hi
    have ic : i≠c := fun eq => hi (eq ▸ hc)
    simp [x',Function.update_of_ne ic,zeroOn,hi]
  · apply decide_eq_false
    rintro ⟨i,si,j,sj,ij,xi,xj⟩
    by_cases ic : i=c
    · subst i
      have jc : j ≠ c := by intro eq; subst j; rw [irr] at ij; contradiction
      rw [low j (fence j sj ij) jc] at xj
      contradiction
    by_cases jc : j=c
    · subst j
      rw [low i (fence i si ((sym c i).trans ij)) ic] at xi
      contradiction
    have bad : edgeOn E s (zeroOn D x) := ⟨i,si,j,sj,ij,
      by simpa only [x',Function.update_of_ne ic] using xi,
      by simpa only [x',Function.update_of_ne jc] using xj⟩
    have yes : hit E s (zeroOn D x)=true := decide_eq_true bad
    rw [off] at yes
    contradiction
  · apply onPair E (inside hy) (inside hc) yc
    · simp
    · simp [x',Function.update_of_ne (Ne.symm ne)]

end PEqualNP.Outside.L_meta_9838.MaskEar
namespace PEqualNP.Outside.L_meta_9838.MaskEar
open PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_5670
def pin (f : X → Bool) (p : V) (b : Bool) : X → Bool := fun x => f (Function.update x p b)
def vary (f : X → Bool) := ∃ x y, f x ≠ f y
def flip (f : X → Bool) (p : V) := ∃ x, f (Function.update x p (!(x p))) ≠ f x
variable (E : V → V → Bool)
theorem onPair {s : Finset V} {a b : V} (ha : a∈s) (hb : b∈s) (e : E a b=true)
    {x : X} (xa : x a=true) (xb : x b=true) : hit E s x=true :=
  decide_eq_true ⟨a,ha,b,hb,e,xa,xb⟩
theorem onAtMost (irr : ∀ v,E v v=false) (s : Finset V) (q : V) (x : X)
    (small : ∀ v, x v=true → v=q) : hit E s x=false := by
  apply decide_eq_false
  rintro ⟨a,_,b,_,inc,xa,xb⟩
  rw [small a xa,small b xb,irr] at inc
  contradiction

theorem pinOff (sym : ∀ a b,E a b=E b a) (irr : ∀ a,E a a=false) (s : Finset V) (p : V)
    (fresh : p ∉ s) : pin (hit E (insert p s)) p false = hit E s := by
  funext x
  change hit E (insert p s) (Function.update x p false) = hit E s x
  rw [grow E sym irr]
  simp only [Function.update_self,Bool.false_and,Bool.or_false]
  apply hit_congr E
  intro v hv
  exact Function.update_of_ne (fun (e : v=p) => fresh (e ▸ hv)) false x

theorem activeEdge (irr : ∀ a,E a a=false) (s : Finset V) (p q : V)
    (ps : p∈s) (qs : q∈s) (off : p≠q) (edge : E p q=true) : flip (hit E s) p := by
  let x : X := fun i => decide (i=q)
  have low := onAtMost E irr s q x (by simp [x])
  have pq : x p=false := by simp [x,off]
  have hi : hit E s (Function.update x p (!(x p)))=true := by
    apply onPair E ps qs edge
    · simp [pq]
    · simp [x,Function.update_of_ne (Ne.symm off)]
  exact ⟨x,by simp [hi,low]⟩

theorem activeGraph (irr : ∀ a,E a a=false) {s : Finset V} {a b : V}
    (ain : a∈s) (bin : b∈s) (edge : E a b=true) : vary (hit E s) := by
  have off := onAtMost E irr s a (fun _=>false) (by simp)
  have on := onPair E ain bin edge (x:=fun _=>true) rfl rfl
  exact ⟨fun _=>false,fun _=>true,by rw [off,on]; decide⟩

def fan (t : Finset V) (x : X) : Bool := decide (∃ i∈t,x i=true)
def mixed (s t : Finset V) (x : X) := hit E s x || fan t x

theorem singleSpill {s t : Finset V} {u : V} (outside : u∉s) (un : u∉t) :
    pin (mixed E s (insert u t)) u false = mixed E s t := by
  funext x
  change (hit E s (Function.update x u false) || fan (insert u t) (Function.update x u false)) = _
  have same : hit E s (Function.update x u false) = hit E s x := by
    apply hit_congr E
    intro v hv
    exact Function.update_of_ne (fun (e : v=u) => outside (e ▸ hv)) false x
  rw [same]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [fan,decide_eq_true_eq,Finset.mem_insert]
  constructor
  · rintro ⟨v,h,xv⟩
    rcases h with rfl|h
    · simp at xv
    · exact ⟨v,h,by simpa only [Function.update_of_ne (fun (eq : v=u) => un (eq ▸ h))] using xv⟩
  · rintro ⟨v,h,xv⟩
    exact ⟨v,Or.inr h,by simpa only [Function.update_of_ne (fun (eq : v=u) => un (eq ▸ h))] using xv⟩

theorem mixVary (irr : ∀ a,E a a=false) {s : Finset V} (t : Finset V) {a b : V}
    (ha : a∈s) (hb : b∈s) (e : E a b=true) : vary (mixed E s t) := by
  have low := onAtMost E irr s a (fun _=>false) (by simp)
  have high := onPair E ha hb e (x:=fun _=>true) rfl rfl
  refine ⟨fun _=>false,fun _=>true,?_⟩
  simp [mixed,low,high,fan]

theorem spillCost (irr : ∀ a,E a a=false) {s : Finset V} (t : Finset V) (dis : Disjoint t s)
    {a b : V} (ha : a∈s) (hb : b∈s) (e : E a b=true)
    {k : Nat} (low : ¬HasCircuitSize 40 (hit E s) k) :
    ¬HasCircuitSize 40 (mixed E s t) (k+t.card) := by
  induction t using Finset.induction_on with
  | empty =>
    have eq : mixed E s ∅ = hit E s := by funext x; simp [mixed,fan]
    simpa [eq] using low
  | @insert u t un ih =>
    have ut : u∈insert u t := Finset.mem_insert_self _ _
    have us : u∉s := fun h => Finset.disjoint_left.mp dis ut h
    have small : Disjoint t s := Finset.disjoint_left.mpr
      (fun v hv hs => Finset.disjoint_left.mp dis (Finset.mem_insert_of_mem hv) hs)
    have eq := singleSpill E us un
    have dep : flip (mixed E s (insert u t)) u := by
      let z : X := fun _=>false
      have lowZ := onAtMost E irr s a z (by simp [z])
      have hi : fan (insert u t) (Function.update z u (!(z u)))=true := by
        apply decide_eq_true
        exact ⟨u,ut,by simp [z]⟩
      refine ⟨z,?_⟩
      simp [mixed,hi,lowZ,fan,z]
    have live : vary (pin (mixed E s (insert u t)) u false) :=
      eq.symm ▸ mixVary E irr t ha hb e
    intro h
    have cap : HasCircuitSize 40 (mixed E s (insert u t)) ((k+t.card)+1) := by
      simpa only [Finset.card_insert_of_notMem un,Nat.add_assoc] using h
    have next := Base.Forest.one_gate_at 39 _ u false (k+t.card) dep live cap
    exact ih small (eq ▸ next)
def Lower (f : X → Bool) (w : Nat) := ∀ t, HasCircuitSize 40 f t → w ≤ t

theorem lower_of_no {f : X → Bool} {k : Nat} (h : ¬HasCircuitSize 40 f k) : Lower f (k+1) := by
  intro t ct
  by_contra miss
  obtain ⟨c,l,s,e⟩ := ct
  exact h ⟨c,l,s.trans (by omega),e⟩

theorem readerLower (f : X → Bool) (used : V → Prop) (k : Nat)
    (dep : ∃ p, flip f p) (live : ∀ p, flip f p → ∀ b, vary (pin f p b))
    (nf : ∀ p q, p≠q → flip f p → flip f q → ¬∃ a b : Bool, ∀ x : X,
      f (Function.update (Function.update x p (!a)) q b) =
        f (Function.update (Function.update x p a) q (!b)) ∧
      f (Function.update (Function.update x p a) q (!b)) =
        f (Function.update (Function.update x p (!a)) q (!b)))
    (inert : ∀ p, ¬used p → ∀ b, pin f p b = f)
    (pay : ∀ p, used p → ∀ b t, HasCircuitSize 40 (pin f p b) t → k ≤ t+(if b then 4 else 3)) :
    Lower f k := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ct
    rcases Base.readerTheorem 39 f t dep live nf ct with ⟨p,u,ht,hp⟩|⟨p,u,ht,hp⟩
    · by_cases active : used p
      · exact (pay p active false u hp).trans ht
      · have eq := inert p active false
        have bound := ih u (by omega) (eq ▸ hp)
        omega
    · by_cases active : used p
      · exact (pay p active true u hp).trans ht
      · have eq := inert p active true
        have bound := ih u (by omega) (eq ▸ hp)
        omega

def near (s : Finset V) (p : V) := (s.erase p).filter (fun q => E p q)
def distant (s : Finset V) (p : V) := s.erase p \ near E s p

theorem thinUnion (s t : Finset V) (x : X) :
    (hit E s x || fan t x) = mixed E (s \ t) t x := by
  apply Bool.eq_iff_iff.mpr
  simp only [mixed,Bool.or_eq_true,hit,edgeOn,fan,decide_eq_true_eq]
  constructor
  · rintro (⟨a,ha,b,hb,ab,ax,bx⟩|yes)
    · by_cases ap : a∈t
      · exact Or.inr ⟨a,ap,ax⟩
      · by_cases bp : b∈t
        · exact Or.inr ⟨b,bp,bx⟩
        · exact Or.inl ⟨a,Finset.mem_sdiff.mpr ⟨ha,ap⟩,b,Finset.mem_sdiff.mpr ⟨hb,bp⟩,ab,ax,bx⟩
    · exact Or.inr yes
  · rintro (⟨a,ha,b,hb,ab,ax,bx⟩|yes)
    · exact Or.inl ⟨a,(Finset.mem_sdiff.mp ha).1,b,(Finset.mem_sdiff.mp hb).1,ab,ax,bx⟩
    · exact Or.inr yes

theorem nodeFaces (sym : ∀ a b,E a b=E b a) (irr : ∀ a,E a a=false)
    (s : Finset V) (p : V) (mem : p∈s) :
    pin (hit E s) p false = hit E (s.erase p) ∧
    pin (hit E s) p true = mixed E (distant E s p) (near E s p) := by
  have ins := Finset.insert_erase mem
  constructor
  · simpa only [ins] using pinOff E sym irr (s.erase p) p (by simp)
  · funext x
    change hit E s (Function.update x p true) = _
    conv_lhs => rw [←ins, grow E sym irr]
    simp only [Function.update_self,Bool.true_and]
    have same : hit E (s.erase p) (Function.update x p true) = hit E (s.erase p) x := by
      apply hit_congr E
      intro v hv
      exact Function.update_of_ne (Finset.mem_erase.mp hv).1 true x
    have ni : talks E (s.erase p) p (Function.update x p true) = fan (near E s p) x := by
      apply Bool.eq_iff_iff.mpr
      simp only [talks,fan,near,decide_eq_true_eq,Finset.mem_filter]
      constructor
      · rintro ⟨v,mem,e,hitv⟩
        exact ⟨v,⟨mem,e⟩,by simpa only [Function.update_of_ne (Finset.mem_erase.mp mem).1] using hitv⟩
      · rintro ⟨v,⟨mem,e⟩,hitv⟩
        exact ⟨v,mem,e,by simpa only [Function.update_of_ne (Finset.mem_erase.mp mem).1] using hitv⟩
    rw [same,ni]
    exact thinUnion E _ _ _

theorem outsidePin (s : Finset V) (p : V) (unused : p∉s) (z : Bool) : pin (hit E s) p z = hit E s := by
  funext x
  apply hit_congr E
  intro v hv
  exact Function.update_of_ne (fun (eq : v=p) => unused (eq ▸ hv)) z x

theorem usedOfFlip {s : Finset V} {p : V} (h : flip (hit E s) p) : p∈s := by
  by_contra unused
  obtain ⟨x,hx⟩ := h
  apply hx
  exact congrFun (outsidePin E s p unused (!(x p))) x

def lone (r : V) : X := fun v => decide (v=r)
def probe (r p q : V) (a b : Bool) := Function.update (Function.update (lone r) p a) q b
theorem distinguishes (sym : ∀ a b,E a b=E b a) (irr : ∀ a,E a a=false)
    {s : Finset V} {r p q : V} (rp : r≠p) (rq : r≠q) (pq : p≠q)
    (ps : p∈s) (rs : r∈s) (pr : E p r=true) (qr : E q r=false) (a b : Bool) :
    hit E s (probe r p q a b) = a := by
  have hp : probe r p q a b p = a := by simp [probe,Function.update_of_ne pq]
  have hr : probe r p q a b r = true := by
    simp [probe,lone,Function.update_of_ne rp,Function.update_of_ne rq]
  cases a with
  | true => exact onPair E ps rs pr hp hr
  | false =>
    apply decide_eq_false
    rintro ⟨i,_,j,_,edge,yi,yj⟩
    have sm (v : V) (pos : probe r p q false b v = true) : v=q ∨ v=r := by
      by_cases eq : v=q
      · exact Or.inl eq
      right
      by_cases ep : v=p
      · subst v
        rw [hp] at pos
        contradiction
      · simpa [probe,Function.update_of_ne eq,Function.update_of_ne ep,lone] using pos
    rcases sm _ yi with eq|eq <;> subst i <;>
      rcases sm _ yj with eq|eq <;> subst j <;> first | rw [irr] at edge; contradiction | rw [qr] at edge; contradiction | rw [sym r q,qr] at edge; contradiction

theorem swapProbe (r p q : V) (ne : p≠q) (a b : Bool) :
    probe r p q a b = probe r q p b a := by
  funext i
  by_cases hp : i=p
  · subst i
    simp [probe,Function.update_of_ne ne]
  by_cases hq : i=q
  · subst i
    simp [probe,Function.update_of_ne (Ne.symm ne)]
  · simp [probe,Function.update_of_ne hp,Function.update_of_ne hq]

def Separate (s : Finset V) := ∀ p∈s, ∀ q∈s, p≠q →
  ∃ r∈s, r≠p ∧ r≠q ∧ ((E p r=true ∧ E q r=false) ∨ (E q r=true ∧ E p r=false))
def EdgeIn (s : Finset V) := ∃ a∈s, ∃ b∈s,E a b=true

theorem localReader (sym : ∀ a b,E a b=E b a) (irr : ∀ a,E a a=false)
    (s : Finset V) (k : Nat) (existsEdge : EdgeIn E s) (sep : Separate E s)
    (offEdge : ∀ p∈s,EdgeIn E (s.erase p)) (farEdge : ∀ p∈s,EdgeIn E (distant E s p))
    (prices : ∀ p∈s, ∀ b t, HasCircuitSize 40 (pin (hit E s) p b) t →
      k ≤ t+(if b then 4 else 3)) : Lower (hit E s) k := by
  apply readerLower (hit E s) (fun p => p∈s) k
  · obtain ⟨a,am,b,bm,edge⟩ := existsEdge
    have ab : a≠b := by intro h; rw [h,irr] at edge; contradiction
    exact ⟨a,activeEdge E irr s a b am bm ab edge⟩
  · intro p h b
    have ps := usedOfFlip E h
    obtain ⟨lo,hi⟩ := nodeFaces E sym irr s p ps
    cases b with
    | false =>
      rw [lo]
      obtain ⟨a,am,b,bm,ab⟩ := offEdge p ps
      exact activeGraph E irr am bm ab
    | true =>
      rw [hi]
      obtain ⟨a,am,b,bm,ab⟩ := farEdge p ps
      exact mixVary E irr _ am bm ab
  · intro p q ne hp hq
    rintro ⟨a,b,both⟩
    have ps := usedOfFlip E hp
    have qs := usedOfFlip E hq
    obtain ⟨r,rs,rp,rq,dir⟩ := sep p ps q qs ne
    have e := (both (lone r)).1
    change hit E s (probe r p q (!a) b) = hit E s (probe r p q a (!b)) at e
    rcases dir with ⟨pr,qr⟩ | ⟨qr,pr⟩
    · rw [distinguishes E sym irr rp rq ne ps rs pr qr,distinguishes E sym irr rp rq ne ps rs pr qr] at e
      cases a <;> contradiction
    · rw [swapProbe r p q ne (!a) b,swapProbe r p q ne a (!b),
          distinguishes E sym irr rq rp (Ne.symm ne) qs rs qr pr,
          distinguishes E sym irr rq rp (Ne.symm ne) qs rs qr pr] at e
      cases b <;> contradiction
  · exact outsidePin E s
  · exact prices

theorem pinPrice (sym : ∀ a b,E a b=E b a) (irr : ∀ a,E a a=false)
    {s : Finset V} (p : V) (ps : p∈s) (v0 v1 k : Nat)
    (edge : EdgeIn E (distant E s p))
    (falseC : ¬HasCircuitSize 40 (hit E (s.erase p)) v0)
    (trueC : ¬HasCircuitSize 40 (hit E (distant E s p)) v1)
    (lo : k ≤ v0+1+3) (hi : k ≤ v1+(near E s p).card+1+4) :
    ∀ b t, HasCircuitSize 40 (pin (hit E s) p b) t → k ≤ t+(if b then 4 else 3) := by
  obtain ⟨f0,f1⟩ := nodeFaces E sym irr s p ps
  intro b t h
  cases b
  · rw [f0] at h
    have pay := lower_of_no falseC t h
    simp only [Bool.false_eq_true,if_false]
    omega
  · rw [f1] at h
    obtain ⟨a,am,b,bm,ab⟩ := edge
    have dis : Disjoint (near E s p) (distant E s p) := by
      apply Finset.disjoint_left.mpr
      intro v n d
      exact (Finset.mem_sdiff.mp d).2 n
    have pay := lower_of_no (spillCost E irr _ dis am bm ab trueC) t h
    simp only [if_true]
    omega

open PEqualNP.MetaComplexity.EdgeFn
theorem innerWindow (sym : ∀ a b, E a b = E b a) (irr : ∀ a, E a a=false)
    (s D : Finset V) (inside : D ⊆ s)
    (guarded : ∀ y ∈ D, ∃ c ∈ D, E y c = true ∧ ∀ z ∈ s, E c z = true → z ∈ D)
    (y : V) (hy : y ∈ D) (x : X) (off : hit E s (zeroOn D x) = false) :
    ∃ x' : X, (∀ i, i ∉ D → x' i = x i) ∧ x' y = false ∧ hit E s x'=false ∧
      hit E s (Function.update x' y true)=true := by
  obtain ⟨c,hc,yc,fence⟩ := guarded y hy
  have ne : y ≠ c := by intro eq; subst c; rw [irr] at yc; contradiction
  let x' := Function.update (zeroOn D x) c true
  have low (i : V) (hi : i∈D) (ic : i≠c) : x' i = false := by
    simp [x', Function.update_of_ne ic, zeroOn, hi]
  refine ⟨x',?_,low y hy ne,?_,?_⟩
  · intro i hi
    have ic : i≠c := fun eq => hi (eq ▸ hc)
    simp [x',Function.update_of_ne ic,zeroOn,hi]
  · apply decide_eq_false
    rintro ⟨i,si,j,sj,ij,xi,xj⟩
    by_cases ic : i=c
    · subst i
      have jc : j ≠ c := by intro eq; subst j; rw [irr] at ij; contradiction
      rw [low j (fence j sj ij) jc] at xj
      contradiction
    by_cases jc : j=c
    · subst j
      rw [low i (fence i si ((sym c i).trans ij)) ic] at xi
      contradiction
    have bad : edgeOn E s (zeroOn D x) := ⟨i,si,j,sj,ij,
      by simpa only [x',Function.update_of_ne ic] using xi,
      by simpa only [x',Function.update_of_ne jc] using xj⟩
    have yes : hit E s (zeroOn D x)=true := decide_eq_true bad
    rw [off] at yes
    contradiction
  · apply onPair E (inside hy) (inside hc) yc
    · simp
    · simp [x',Function.update_of_ne (Ne.symm ne)]

end PEqualNP.Outside.L_meta_9838.MaskEar
