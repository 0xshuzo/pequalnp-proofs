import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_554_aux.HashCover
variable {P H : Type} [DecidableEq P] [DecidableEq H]

def cover (ok : P→H→Bool) (R : Finset P) (h : H) := R.filter (fun p=>ok p h=true)
def wins (ok : P→H→Bool) (D : Finset H) (p : P) := D.filter (fun h=>ok p h=true)

theorem choice (ok : P→H→Bool) (D : Finset H) (nonempty : D.Nonempty) (b : Nat)
    (R : Finset P) (density : ∀ p∈R,D.card≤b*(wins ok D p).card) :
    ∃h∈D,R.card≤b*(cover ok R h).card := by
  classical
  obtain ⟨h,hh,top⟩:=Finset.exists_max_image D (fun h=>(cover ok R h).card) nonempty
  refine ⟨h,hh,?_⟩
  have tally : ∑p∈R,(wins ok D p).card=∑h∈D,(cover ok R h).card := by
    simp only [wins,cover,Finset.card_filter]
    exact Finset.sum_comm
  have lt:=Finset.sum_le_sum density
  simp only [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,tally] at lt
  have le:=Finset.sum_le_sum (fun j hj=>top j hj)
  simp only [Finset.sum_const,nsmul_eq_mul] at le
  have p:=Finset.card_pos.mpr nonempty
  refine Nat.le_of_mul_le_mul_right (show R.card*D.card≤(b*(cover ok R h).card)*D.card from ?_) p
  exact lt.trans (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left b le)

def Done (ok : P→H→Bool) (R U : Finset P) (A : Finset H) :=
  U⊆R ∧ ∀p∈R,p∉U → ∃h∈A,ok p h=true

theorem join {ok : P→H→Bool} {R U V : Finset P} {A B : Finset H}
    (a : Done ok R U A) (b : Done ok U V B) : Done ok R V (A∪B) := by
  refine ⟨b.1.trans a.1,?_⟩
  intro p hp nv
  by_cases hu : p∈U
  · obtain ⟨h,hh,yes⟩:=b.2 p hu nv
    exact ⟨h,Finset.mem_union_right _ hh,yes⟩
  · obtain ⟨h,hh,yes⟩:=a.2 p hp hu
    exact ⟨h,Finset.mem_union_left _ hh,yes⟩

theorem advance (ok : P→H→Bool) (R : Finset P) (b t : Nat)
    (choose : ∀U⊆R,∃h,U.card≤b*(cover ok U h).card) :
    ∃U A, Done ok R U A ∧ A.card≤t ∧ t*U.card≤b*(R.card-U.card) := by
  induction t with
  | zero => exact ⟨R,∅,⟨Finset.Subset.rfl,by simp⟩,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨U,A,done,sz,price⟩:=ih
    obtain ⟨h,r⟩:=choose U done.1
    let V:=U\cover ok U h
    have sub : V⊆U := Finset.sdiff_subset
    have eq : V.card+(cover ok U h).card=U.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have co : Done ok U V {h} := by
      refine ⟨sub,?_⟩
      intro p hp no
      have pyes : p∈cover ok U h := by by_contra bad;exact no (Finset.mem_sdiff.mpr ⟨hp,bad⟩)
      exact ⟨h,Finset.mem_singleton_self _,(Finset.mem_filter.mp pyes).2⟩
    refine ⟨V,A∪{h},join done co,?_,?_⟩
    · have z:=Finset.card_union_le A {h}
      simp only [Finset.card_singleton] at z
      omega
    · have a:=Finset.card_le_card done.1
      have z:=Finset.card_le_card sub
      have diff : R.card-V.card=(R.card-U.card)+(cover ok U h).card := by omega
      rw [diff,Nat.mul_add,Nat.succ_mul]
      exact Nat.add_le_add ((Nat.mul_le_mul_left t z).trans price) (z.trans r)

theorem rounds (ok : P→H→Bool) (R : Finset P) (b j : Nat) (pos : 0<b)
    (choose : ∀U⊆R,∃h,U.card≤b*(cover ok U h).card) :
    ∃U A, Done ok R U A ∧ A.card≤j*b ∧ 2^j*U.card≤R.card := by
  induction j with
  | zero => exact ⟨R,∅,⟨Finset.Subset.rfl,by simp⟩,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨U,A,done,sz,price⟩:=ih
    obtain ⟨V,B,co,sz',pay⟩:=advance ok U b b (fun T h=>choose T (h.trans done.1))
    have small : V.card ≤ U.card-V.card := Nat.le_of_mul_le_mul_left pay pos
    have sub:=Finset.card_le_card co.1
    have hh : 2*V.card≤U.card := by omega
    refine ⟨V,A∪B,join done co,?_,?_⟩
    · have z:=Finset.card_union_le A B
      rw [Nat.succ_mul]
      omega
    · rw [pow_succ,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ hh).trans price

theorem small_family (ok : P→H→Bool) (R : Finset P) (D : Finset H) (nonempty : D.Nonempty)
    (b n : Nat) (pos : 0<b) (total : R.card≤2^n)
    (density : ∀p∈R,D.card≤b*(wins ok D p).card) :
    ∃A : Finset H,A.card≤(n+1)*b ∧ ∀p∈R,∃h∈A,ok p h=true := by
  have pick (U : Finset P) (sub : U⊆R) : ∃h,U.card≤b*(cover ok U h).card := by
    obtain ⟨h,_,ok⟩:=choice ok D nonempty b U (fun p hp=>density p (sub hp))
    exact ⟨h,ok⟩
  obtain ⟨U,A,done,sz,pay⟩:=rounds ok R b (n+1) pos pick
  refine ⟨A,sz,?_⟩
  intro p hp
  apply done.2 p hp
  intro hu
  have non:=Finset.card_pos.mpr ⟨p,hu⟩
  have lim:=Nat.mul_le_mul_left (2^(n+1)) non
  have power : 0<2^n := by positivity
  rw [pow_succ] at pay lim
  omega

end PEqualNP.Outside.L_clb_554_aux.HashCover


namespace PEqualNP.Outside.L_clb_554_aux.HashDensity

variable {V : Type} [DecidableEq V] [Fintype V]

noncomputable def good (k : Nat) (s : Finset V) : Finset (V → Fin (2*k)) := by
  classical
  exact Finset.univ.filter (fun h=> Set.InjOn h (↑s : Set V))

theorem mem_good {k : Nat} {s : Finset V} {h : V → Fin (2*k)} :
    h∈good k s ↔ Set.InjOn h (↑s : Set V) := by
  classical
  simp [good]

theorem step {k : Nat} (hk : 0<k) {s : Finset V} (hs : s.card≤k) {i : V} (hi : i∉s) :
    (good k s).card≤2*(good k (insert i s)).card := by
  classical
  let colors := (Finset.univ : Finset (Fin (2*k)))
  let fiber (h : V → Fin (2*k)) := ({h} : Finset (V → Fin (2*k))) ×ˢ (colors \ s.image h)
  let A := (good k s).biUnion fiber
  have dis : ∀h∈good k s,∀g∈good k s,h≠g → Disjoint (fiber h) (fiber g) := by
    intro h _ g _ ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have p:=Finset.mem_singleton.mp (Finset.mem_product.mp hx).1
    have q:=Finset.mem_singleton.mp (Finset.mem_product.mp hy).1
    exact ne (p.symm.trans q)
  have lower : (good k s).card*k≤A.card := by
    change _≤((good k s).biUnion fiber).card
    rw [Finset.card_biUnion (by
      intro h hh g hg ne
      exact dis h hh g hg ne)]
    calc
      _ = ∑ _h ∈ good k s, k := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro h _
        have sum:=Finset.card_sdiff_add_card_eq_card (show s.image h⊆colors from Finset.subset_univ _)
        have le:=Finset.card_image_le (s:=s) (f:=h)
        have top : colors.card=2*k := by simp [colors]
        simp only [fiber,Finset.card_product,Finset.card_singleton,one_mul]
        omega
  let tag (p : (V → Fin (2*k)) × Fin (2*k)) := (Function.update p.1 i p.2, p.1 i)
  have inj : Function.Injective tag := by
    rintro ⟨h,c⟩ ⟨g,d⟩ eq
    have funs : Function.update h i c=Function.update g i d := congrArg Prod.fst eq
    have old : h i = g i := congrArg Prod.snd eq
    have cd : c=d := by simpa using congrFun funs i
    have hg : h=g := by
      funext x
      by_cases e : x=i
      · simpa [e] using old
      · simpa [Function.update_of_ne e] using congrFun funs x
    exact Prod.ext hg cd
  have land : ∀p∈A,tag p∈(good k (insert i s)) ×ˢ colors := by
    rintro ⟨h,c⟩ hp
    obtain ⟨g,hg,mem⟩:=Finset.mem_biUnion.mp hp
    obtain ⟨singleton,diff⟩:=Finset.mem_product.mp mem
    have hg' : h=g := Finset.mem_singleton.mp singleton
    subst g
    have avoid:= (Finset.mem_sdiff.mp diff).2
    refine Finset.mem_product.mpr ⟨mem_good.mpr ?_,Finset.mem_univ _⟩
    intro x hx y hy eq
    change x∈insert i s at hx
    change y∈insert i s at hy
    change Function.update h i c x=Function.update h i c y at eq
    by_cases ex : x=i
    · subst x
      by_cases ey : y=i
      · exact ey.symm
      · have oy := (Finset.mem_insert.mp hy).resolve_left ey
        have bad : h y=c := by simpa [Function.update_of_ne ey] using eq.symm
        exact False.elim (avoid (Finset.mem_image.mpr ⟨y,oy,bad⟩))
    · have ox := (Finset.mem_insert.mp hx).resolve_left ex
      by_cases ey : y=i
      · subst y
        have bad : h x=c := by simpa [Function.update_of_ne ex] using eq
        exact False.elim (avoid (Finset.mem_image.mpr ⟨x,ox,bad⟩))
      · have oy := (Finset.mem_insert.mp hy).resolve_left ey
        exact (mem_good.mp hg) ox oy (by simpa [Function.update_of_ne ex,Function.update_of_ne ey] using eq)
  have upper := Finset.card_le_card (show A.image tag ⊆ (good k (insert i s)) ×ˢ colors from
    fun x hx => by obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx; exact land p hp)
  rw [Finset.card_image_of_injective _ inj, Finset.card_product] at upper
  have cap : colors.card = 2*k := by simp [colors]
  rw [cap] at upper
  apply Nat.le_of_mul_le_mul_right _ hk
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using lower.trans upper

theorem density (k : Nat) (hk : 0<k) (s : Finset V) (hs : s.card≤k) :
    Fintype.card (V→Fin (2*k)) ≤ 2^s.card*(good k s).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [good, Set.InjOn]
  | @insert i s hi ih =>
    have le : s.card≤k := by rw [Finset.card_insert_of_notMem hi] at hs; omega
    have a:=ih le
    have b:=Nat.mul_le_mul_left (2^s.card) (step hk le hi)
    rw [Finset.card_insert_of_notMem hi,pow_succ,Nat.mul_assoc]
    exact a.trans b

end PEqualNP.Outside.L_clb_554_aux.HashDensity


namespace PEqualNP.Outside.L_clb_554_aux.ColorGuard
variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K] [Fintype K]
abbrev Rule (V : Type) := Finset V→Bool
abbrev Rails (V : Type) := Finset V→Finset V→Bool

def pos (h : V→K) (J : Finset K) (x : Finset V) := x.filter (fun i=>h i∈J)
def neg (h : V→K) (J : Finset K) (x : Finset V) :=
  Finset.univ.filter (fun i=> h i∉J ∨ ∃j∈x,j≠i ∧ h j=h i)
def test (D : Rails V) (h : V→K) (J : Finset K) : Rule V := fun x => D (pos h J x) (neg h J x)

theorem mono_test {D : Rails V}
    (inc : ∀ {a b u v},a⊆b → u⊆v → D a u=true → D b v=true)
    (h : V→K) (J : Finset K) {x y : Finset V} (sub : x⊆y) :
    test D h J x=true → test D h J y=true := by
  apply inc
  · intro i hi
    have z:=Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨sub z.1,z.2⟩
  · intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases (Finset.mem_filter.mp hi).2 with absent|⟨j,hj,ne,eq⟩
    · exact Or.inl absent
    · exact Or.inr ⟨j,sub hj,ne,eq⟩

theorem positive {D : Rails V} {f : Rule V}
    (diag : ∀x,D x xᶜ=f x)
    (inc : ∀ {a t u},t⊆u → D a t=true → D a u=true)
    {x : Finset V} (yes : f x=true) (h : V→K) :
    test D h (x.image h) x=true := by
  have hp : pos h (x.image h) x=x := by
    ext i
    simp only [pos,Finset.mem_filter]
    exact ⟨And.left,fun m=>⟨m,Finset.mem_image_of_mem h m⟩⟩
  have hn : xᶜ⊆neg h (x.image h) x := by
    intro i hi
    have outside:=Finset.mem_compl.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_cases m : h i∈x.image h
    · obtain ⟨j,hj,eq⟩:=Finset.mem_image.mp m
      exact Or.inr ⟨j,hj,fun e=>outside (e ▸ hj),eq⟩
    · exact Or.inl m
  unfold test
  rw [hp]
  exact inc hn ((diag x).trans yes)

theorem negative {D : Rails V} {f : Rule V}
    (diag : ∀x,D x xᶜ=f x)
    (inc : ∀ {a t u},t⊆u → D a t=true → D a u=true)
    (mono : ∀{a b},a⊆b → f a=true → f b=true)
    {y : Finset V} (no : f y=false) {h : V→K}
    (inj : Set.InjOn h (↑y : Set V)) (J : Finset K) :
    test D h J y=false := by
  have hn : neg h J y ⊆ (pos h J y)ᶜ := by
    intro i hi
    apply Finset.mem_compl.mpr
    intro pi
    have z:=Finset.mem_filter.mp pi
    rcases (Finset.mem_filter.mp hi).2 with absent|⟨j,hj,ne,eq⟩
    · exact absent z.2
    · exact ne (inj hj z.1 eq)
  cases eq : test D h J y with
  | false => rfl
  | true =>
    have z:=inc hn eq
    rw [diag] at z
    have bad:=mono (Finset.filter_subset _ y) z
    rw [no] at bad
    contradiction

def circuit (D : Rails V) (H : Finset (V→K)) : Rule V := fun x =>
  decide (∀h∈H,∃J∈(Finset.univ : Finset K).powerset,test D h J x=true)

theorem monotonic {D : Rails V} (H : Finset (V→K))
    (inc : ∀ {a b u v},a⊆b → u⊆v → D a u=true → D b v=true)
    {x y : Finset V} (sub : x⊆y) (hx : circuit D H x=true) : circuit D H y=true := by
  apply decide_eq_true
  intro h hh
  obtain ⟨J,hj,fit⟩:=of_decide_eq_true hx h hh
  exact ⟨J,hj,mono_test inc h J sub fit⟩

theorem sparse_agree {D : Rails V} {f : Rule V} (H : Finset (V→K)) (k : Nat)
    (diag : ∀x,D x xᶜ=f x)
    (inc : ∀ {a t u},t⊆u → D a t=true → D a u=true)
    (mono : ∀{a b},a⊆b → f a=true → f b=true)
    (perfect : ∀y : Finset V,y.card≤k → ∃h∈H,Set.InjOn h (↑y : Set V))
    {x : Finset V} (small : x.card≤k) : circuit D H x=f x := by
  cases ans : f x with
  | false =>
    apply decide_eq_false
    intro all
    obtain ⟨h,hh,hx⟩:=perfect x small
    obtain ⟨J,j,yes⟩:=all h hh
    rw [negative diag inc mono ans hx J] at yes
    contradiction
  | true =>
    apply decide_eq_true
    intro h hh
    exact ⟨x.image h,Finset.mem_powerset.mpr (Finset.subset_univ _),positive diag inc ans h⟩

end PEqualNP.Outside.L_clb_554_aux.ColorGuard

namespace PEqualNP.Outside.L_clb_554_aux
open ColorGuard

theorem sparse_family {V : Type} [DecidableEq V] [Fintype V] (k : Nat) (hk : 0<k) :
    ∃H : Finset (V→Fin (2*k)), H.card≤(Fintype.card V+1)*2^k ∧
      ∀y : Finset V,y.card≤k → ∃h∈H,Set.InjOn h (↑y : Set V) := by
  classical
  let D := (Finset.univ : Finset (V→Fin (2*k)))
  let R := (Finset.univ : Finset V).powerset.filter (fun y=>y.card≤k)
  let ok (p : Finset V) (h : V→Fin (2*k)) := decide (Set.InjOn h (↑p : Set V))
  have cap : R.card≤2^Fintype.card V := by
    simpa [R] using Finset.card_le_card (Finset.filter_subset (fun y : Finset V=>y.card≤k) Finset.univ.powerset)
  have inhabited : D.Nonempty := ⟨fun _=>⟨0,by omega⟩,Finset.mem_univ _⟩
  have bound (p : Finset V) (hp : p∈R) : D.card≤2^k*(HashCover.wins ok D p).card := by
    have small := (Finset.mem_filter.mp hp).2
    have eq : HashCover.wins ok D p=HashDensity.good k p := by ext h; simp [HashCover.wins,D,ok,HashDensity.mem_good]
    rw [eq]
    calc D.card≤2^p.card*(HashDensity.good k p).card := by simpa [D] using HashDensity.density k hk p small
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) small)
  obtain ⟨H,card,yes⟩:=HashCover.small_family ok R D inhabited (2^k) (Fintype.card V) (by positivity) cap bound
  refine ⟨H,card,?_⟩
  intro y hy
  obtain ⟨h,hH,good⟩:=yes y (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hy⟩)
  exact ⟨h,hH,of_decide_eq_true good⟩

theorem sparse_simulation {V : Type} [DecidableEq V] [Fintype V] (k : Nat) (hk : 0<k)
    (D : Rails V) (f : Rule V) (diag : ∀x,D x xᶜ=f x)
    (inc : ∀ {a b u v},a⊆b → u⊆v → D a u=true → D b v=true)
    (mono : ∀{a b},a⊆b → f a=true → f b=true) :
    ∃H : Finset (V→Fin (2*k)), H.card≤(Fintype.card V+1)*2^k ∧
      (∀{x y},x⊆y → circuit D H x=true → circuit D H y=true) ∧
      ∀x : Finset V,x.card≤k → circuit D H x=f x := by
  obtain ⟨H,size,perfect⟩:=sparse_family (V:=V) k hk
  exact ⟨H,size,(fun sub=>monotonic H inc sub),fun x hx=>sparse_agree H k diag
    (fun sub=>inc (fun _ h=>h) sub) mono perfect hx⟩

end PEqualNP.Outside.L_clb_554_aux
