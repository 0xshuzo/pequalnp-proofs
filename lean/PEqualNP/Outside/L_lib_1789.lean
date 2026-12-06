import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1789_aux

private abbrev Word (α : Type) := α → Bool

private def sign (b : Bool) : ℤ := if b then -1 else 1

private theorem sign_sq (b : Bool) : sign b * sign b=1 := by cases b <;> decide

private def parity {d : ℕ} (x : Word (Fin d)) : ℤ := ∏ i, sign (x i)

private def lit {d : ℕ} (j : Fin d) (s : Bool) (x : Word (Fin d)) : Bool := Bool.xor (x j) s

private def literal {d : ℕ} (g : Word (Fin d) → Bool) : Prop :=
  (∃ b : Bool, ∀ x, g x=b) ∨ ∃ j s, ∀ x, g x=lit j s x

private def matchAt {α : Type} (x y : Word α) (S : Finset α) : Prop := ∀ a∈S, x a=y a

private noncomputable def sectionSum {α : Type} [Fintype α] [DecidableEq α]
    (f : Word α → ℤ) (S : Finset α) (p : Word α) : ℤ := by
  classical
  exact ∑ x, if matchAt x p S then f x else 0

private def vanish {α : Type} [Fintype α] [DecidableEq α] (t : ℕ) (f : Word α → ℤ) : Prop :=
  ∀ S : Finset α, S.card≤t → ∀ p, sectionSum f S p=0

private noncomputable def supp {α : Type} [Fintype α] [DecidableEq α] (f : Word α → ℤ) : Finset (Word α) := by
  classical
  exact Finset.univ.filter (fun x => f x≠0)

private theorem mem_supp {α : Type} [Fintype α] [DecidableEq α] {f : Word α → ℤ} {x : Word α} :
    x∈supp f ↔ f x≠0 := by simp [supp]

private theorem vanish_total {α : Type} [Fintype α] [DecidableEq α] {t : ℕ} {f : Word α → ℤ} (h : vanish t f) :
    (∑ x, f x)=0 := by
  simpa [sectionSum,matchAt] using h ∅ (by simp) (fun _ => false)

private noncomputable def embedWord {α : Type} (a : α) (b : Bool) (x : Word {i : α // i≠a}) : Word α := by
  classical
  exact fun i => if h : i=a then b else x ⟨i,h⟩

private theorem emb_self {α : Type} (a : α) (b : Bool) (x : Word {i : α // i≠a}) : embedWord a b x a=b := by
  simp [embedWord]

private theorem emb_other {α : Type} (a : α) (b : Bool) (x : Word {i : α // i≠a}) (i : {i : α // i≠a}) :
    embedWord a b x i.val=x i := by simp [embedWord,i.property]

private noncomputable def splitWord {α : Type} (a : α) : Word α ≃ Bool × Word {i : α // i≠a} :=
  ⟨fun x => (x a,fun i => x i.val),fun bx => embedWord a bx.1 bx.2,
    fun x => by funext i; by_cases h : i=a <;> simp [embedWord,h],
    fun ⟨b,x⟩ => Prod.ext (emb_self _ _ _) (funext (emb_other _ _ _))⟩

private noncomputable def fiber {α : Type} (f : Word α → ℤ) (a : α) (b : Bool) : Word {i : α // i≠a} → ℤ :=
  fun x => f (embedWord a b x)

private theorem sum_bool (f : Bool → ℤ) : ∑ b, f b = f false+f true := by
  have h : (Finset.univ : Finset Bool)={false,true} := by ext b; cases b <;> simp
  rw [h,Finset.sum_insert (by simp),Finset.sum_singleton]

private theorem support_split {α : Type} [Fintype α] [DecidableEq α] (f : Word α → ℤ) (a : α) :
    (supp f).card=(supp (fiber f a false)).card+(supp (fiber f a true)).card := by
  classical
  let E := splitWord a
  have he : (supp f).map E.toEmbedding =
      (({false} : Finset Bool) ×ˢ supp (fiber f a false)) ∪
      (({true} : Finset Bool) ×ˢ supp (fiber f a true)) := by
    ext ⟨b,x⟩
    have h (w : Word α) : E w=(b,x) ↔ w=embedWord a b x := by
      change E w=(b,x) ↔ w=E.symm (b,x)
      exact (Equiv.eq_symm_apply E).symm
    have h' (b : Bool) : E.symm (b,x)=embedWord a b x := rfl
    cases b <;> simp [Finset.mem_map,h,h',mem_supp,fiber]
  have hd : Disjoint (({false} : Finset Bool) ×ˢ supp (fiber f a false))
      (({true} : Finset Bool) ×ˢ supp (fiber f a true)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨b,x⟩ h1 h2
    have h1' := Finset.mem_singleton.mp (Finset.mem_product.mp h1).1
    have h2' := Finset.mem_singleton.mp (Finset.mem_product.mp h2).1
    cases h1'.symm.trans h2'
  have hh := congrArg Finset.card he
  simpa only [Finset.card_map,Finset.card_union_of_disjoint hd,Finset.card_product,
    Finset.card_singleton,one_mul] using hh

private theorem fiber_vanish {α : Type} [Fintype α] [DecidableEq α] {f : Word α → ℤ} {t : ℕ}
    (h : vanish (t+1) f) (a : α) (b : Bool) : vanish t (fiber f a b) := by
  classical
  intro S hS p
  let im : {i : α // i≠a} ↪ α := ⟨Subtype.val,Subtype.val_injective⟩
  let T := insert a (S.map im)
  have ha : a∉S.map im := by intro hm; obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hm; exact i.property hi
  have ht : T.card≤t+1 := by simpa only [T,Finset.card_insert_of_notMem ha,Finset.card_map] using Nat.succ_le_succ hS
  have he := h T ht (embedWord a b p)
  unfold sectionSum at he ⊢
  rw [← (splitWord a).symm.sum_comp,Fintype.sum_prod_type,sum_bool] at he
  have hx (c : Bool) (x : Word {i : α // i≠a}) :
      matchAt (embedWord a c x) (embedWord a b p) T ↔ c=b ∧ matchAt x p S := by
    constructor
    · intro h
      refine ⟨?_,fun i hi => ?_⟩
      · simpa [emb_self] using h a (Finset.mem_insert_self _ _)
      · simpa [emb_other] using h i.val (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i,hi,rfl⟩))
    · rintro ⟨rfl,h⟩ i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · simp [emb_self]
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
        simpa [im,emb_other] using h j hj
  cases b <;> simpa [splitWord,hx,fiber] using he

private theorem marg_vanish {α : Type} [Fintype α] [DecidableEq α] {f : Word α → ℤ} {t : ℕ}
    (h : vanish t f) (a : α) : vanish t (fun x => fiber f a false x+fiber f a true x) := by
  classical
  intro S hS p
  let im : {i : α // i≠a} ↪ α := ⟨Subtype.val,Subtype.val_injective⟩
  have he := h (S.map im) (by simpa using hS) (embedWord a false p)
  unfold sectionSum at he ⊢
  rw [← (splitWord a).symm.sum_comp,Fintype.sum_prod_type] at he
  have hx (b : Bool) (x : Word {i : α // i≠a}) :
      matchAt (embedWord a b x) (embedWord a false p) (S.map im) ↔ matchAt x p S := by
    constructor
    · intro hh i hi
      simpa [emb_other] using hh i.val (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
    · intro hh i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      simpa [im,emb_other] using hh j hj
  have hb : (∑ x : Word {i : α // i≠a}, ∑ b : Bool,
      if matchAt x p S then f (embedWord a b x) else 0)=0 := by
    rw [Finset.sum_comm]
    simpa [splitWord,hx] using he
  convert hb using 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases he : matchAt x p S <;> simp [he,fiber,sum_bool,add_comm]

private theorem has_split {α : Type} [Fintype α] [DecidableEq α] {t : ℕ} {f : Word α → ℤ}
    (h : vanish t f) (hne : f≠0) :
    ∃ a : α, fiber f a false≠0 ∧ fiber f a true≠0 := by
  classical
  have hs : (supp f).Nonempty := by
    by_contra hn
    apply hne
    funext x
    by_contra he
    exact hn ⟨x,mem_supp.mpr he⟩
  obtain ⟨x,hx⟩ := hs
  have h₂ : ∃ y∈supp f, y≠x := by
    by_contra! hn
    have he := vanish_total h
    have hsum : (∑ y, f y)=f x := by
      apply Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
      intro y _ hy
      by_contra hh
      exact hy (hn y (mem_supp.mpr hh))
    exact (mem_supp.mp hx) (hsum.symm.trans he)
  obtain ⟨y,hy,hxy⟩ := h₂
  have hi : ∃ a, x a≠y a := by by_contra! hh; exact hxy (funext hh).symm
  obtain ⟨a,ha⟩ := hi
  have hx' : fiber f a (x a) (fun i => x i.val) ≠ 0 := by
    change f ((splitWord a).symm ((splitWord a) x))≠0
    rw [Equiv.symm_apply_apply]
    exact mem_supp.mp hx
  have hy' : fiber f a (y a) (fun i => y i.val) ≠ 0 := by
    change f ((splitWord a).symm ((splitWord a) y))≠0
    rw [Equiv.symm_apply_apply]
    exact mem_supp.mp hy
  refine ⟨a,?_,?_⟩ <;>
    cases h1 : x a <;> cases h2 : y a <;> simp only [h1,h2] at hx' hy' ha
  all_goals first | contradiction | exact fun h => hx' (congrFun h _) | exact fun h => hy' (congrFun h _)

private structure Cube (α : Type) (d : ℕ) where
  map : Word (Fin d) → Word α
  coord : Fin d → α
  axis : ∀ u j, map u (coord j)=u j
  form : ∀ a, literal (fun u => map u a)

private theorem Cube.inj {α : Type} {d : ℕ} (C : Cube α d) : Function.Injective C.map := by
  intro x y h
  funext i
  have he := congrFun h (C.coord i)
  simpa [C.axis] using he

private theorem Cube.coordInj {α : Type} {d : ℕ} (C : Cube α d) : Function.Injective C.coord := by
  intro i j he
  classical
  by_contra h
  let u (k : Fin d) := decide (k=i)
  have h1 := C.axis u i
  have h2 := C.axis u j
  rw [he] at h1
  have hh : u i=u j := h1.symm.trans h2
  simp [u,Ne.symm h] at hh

private def reps {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}
    (C : Cube α d) (f : Word α → ℤ) (s : ℤ) : Prop :=
  (∀ u, f (C.map u)=s*parity u) ∧ (∀ x, x∈supp f ↔ ∃ u, C.map u=x)

private theorem parity_split {d : ℕ} (x : Word (Fin (d+1))) :
    parity x=sign (x 0)*parity (fun j : Fin d => x j.succ) := by
  rw [parity,Fin.prod_univ_succ]
  rfl

private noncomputable def liftCube {α : Type} {d : ℕ} (a : α) (C : Cube {i : α // i≠a} d) : Cube α (d+1) where
  map u := embedWord a (u 0) (C.map (fun j => u j.succ))
  coord j := Fin.cases a (fun j => (C.coord j).val) j
  axis := by
    intro u j
    cases j using Fin.cases
    · exact emb_self _ _ _
    · rw [Fin.cases_succ,emb_other,C.axis]
  form := by
    intro i
    by_cases h : i=a
    · subst i
      exact Or.inr ⟨0,false,fun u => by simp [emb_self,lit]⟩
    · let j : {j : α // j≠a} := ⟨i,h⟩
      rcases C.form j with ⟨b,hb⟩|⟨k,b,hb⟩
      · exact Or.inl ⟨b,fun u => (emb_other _ _ _ j).trans (hb _)⟩
      · exact Or.inr ⟨k.succ,b,fun u => (emb_other _ _ _ j).trans (hb _)⟩

private theorem split_reps {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}
    (a : α) {f : Word α → ℤ} {C : Cube {i : α // i≠a} d} {s : ℤ}
    (h0 : reps C (fiber f a false) s) (hn : ∀ x, fiber f a true x= -fiber f a false x) :
    reps (liftCube a C) f s := by
  constructor
  · intro u
    change fiber f a (u 0) (C.map (fun j => u j.succ))=s*parity u
    rw [parity_split]
    cases h : u 0 <;> simp [h,sign,hn,h0.1]
  · intro x
    have he : x=embedWord a (x a) (fun j => x j.val) := ((splitWord a).symm_apply_apply x).symm
    constructor
    · intro hx
      let w : Word {i : α // i≠a} := fun j => x j.val
      have hs : w ∈ supp (fiber f a false) := by
        apply mem_supp.mpr
        intro h
        apply mem_supp.mp hx
        have h' : f x=fiber f a (x a) w := congrArg f he
        cases hh : x a <;> simp [hh,hn,h] at h' <;> exact h'
      obtain ⟨u,hu⟩ := h0.2 w |>.mp hs
      refine ⟨Fin.cases (x a) u,?_⟩
      simpa [liftCube,hu,w] using he.symm
    · rintro ⟨u,rfl⟩
      have h := mem_supp.mp ((h0.2 _).mpr ⟨(fun j => u j.succ),rfl⟩)
      apply mem_supp.mpr
      change fiber f a (u 0) (C.map (fun j => u j.succ))≠0
      cases h' : u 0 <;> simp [h',hn,h]

private theorem parity_unit {d : ℕ} (u : Word (Fin d)) : parity u*parity u=1 := by
  unfold parity
  rw [← Finset.prod_mul_distrib]
  simp [sign_sq]

private noncomputable def glue {α : Type} {d : ℕ} (a : α) (C : Cube {i : α // i≠a} d)
    (g : Word (Fin d) → Bool) (hg : literal g) : Cube α d where
  map u := embedWord a (g u) (C.map u)
  coord j := (C.coord j).val
  axis u j := (emb_other _ _ _ _).trans (C.axis u j)
  form := by
    intro i
    by_cases h : i=a
    · subst i
      simpa only [emb_self] using hg
    · simpa only [emb_other a _ _ (⟨i,h⟩ : {i : α // i≠a})] using C.form ⟨i,h⟩

private theorem assemble {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}
    (a : α) (f : Word α → ℤ) (C : Cube {i : α // i≠a} (d+1)) (s : ℤ)
    (s0 : s≠0) (hC : reps C (fun x => fiber f a false x+fiber f a true x) s)
    (he : ∀ x, fiber f a false x=0 ∨ fiber f a true x=0)
    (J : Cube {i : α // i≠a} d) (w : ℤ) (hw : w≠0) (hJ : reps J (fiber f a false) w) :
    ∃ X : Cube α (d+1), ∃ w : ℤ, w≠0 ∧ reps X f w := by
  classical
  let F := fiber f a false
  let G := fiber f a true
  let H := fun x => F x+G x
  have hit (x : Word {i : α // i≠a}) : F x≠0 → H x≠0 := by
    intro h
    have h' : G x=0 := (he x).resolve_left h
    simp [H,h,h']
  let g (u : Word (Fin (d+1))) := decide (F (C.map u)=0)
  have eval (u : Word (Fin (d+1))) : f (embedWord a (g u) (C.map u))=s*parity u := by
    have h := hC.1 u
    change F (C.map u)+G (C.map u)=s*parity u at h
    by_cases hk : F (C.map u)=0
    · have he : g u=true := by simp [g,hk]
      rw [he]
      change G (C.map u)=_
      simpa only [hk,zero_add] using h
    · have he' : G (C.map u)=0 := (he _).resolve_left hk
      have hh : g u=false := by simp [g,hk]
      rw [hh]
      change F (C.map u)=_
      simpa only [he',add_zero] using h
  have hCond (x : Word α) :
      x∈supp f ↔ ∃ u, embedWord a (g u) (C.map u)=x := by
    constructor
    · intro hx
      let y : Word {i : α // i≠a} := fun i => x i.val
      have hx' : f x = fiber f a (x a) y := congrArg f ((splitWord a).symm_apply_apply x).symm
      have hh : H y≠0 := by
        cases ha : x a
        · rw [ha] at hx'
          exact hit _ (fun h => (mem_supp.mp hx) (hx'.trans h))
        · rw [ha] at hx'
          have hn : G y≠0 := fun h => (mem_supp.mp hx) (hx'.trans h)
          have hz : F y=0 := (he y).resolve_right hn
          simpa only [H,hz,zero_add] using hn
      obtain ⟨u,hu⟩ := (hC.2 y).mp (mem_supp.mpr hh)
      have hb : g u=x a := by
        unfold g
        rw [hu]
        cases ha : x a
        · rw [ha] at hx'
          have hh : F y≠0 := fun h => (mem_supp.mp hx) (hx'.trans h)
          simp [hh]
        · rw [ha] at hx'
          have hh : G y≠0 := fun h => (mem_supp.mp hx) (hx'.trans h)
          have hz : F y=0 := (he y).resolve_right hh
          simp [hz]
      exact ⟨u,by rw [hb,hu]; exact (splitWord a).symm_apply_apply x⟩
    · rintro ⟨u,rfl⟩
      apply mem_supp.mpr
      rw [eval]
      exact mul_ne_zero s0 (fun hh => by have hu := parity_unit u; simp [hh] at hu)
  have hne (u : Word (Fin d)) : F (J.map u)≠0 :=
    mem_supp.mp ((hJ.2 _).mpr ⟨u,rfl⟩)
  let γ (u : Word (Fin d)) : Word (Fin (d+1)) :=
    Classical.choose ((hC.2 (J.map u)).mp (mem_supp.mpr (hit _ (hne u))))
  have γeq (u : Word (Fin d)) : C.map (γ u)=J.map u :=
    Classical.choose_spec ((hC.2 _).mp (mem_supp.mpr (hit _ (hne u))))
  have γinj : Function.Injective γ := fun x y h =>
    J.inj ((γeq x).symm.trans ((congrArg C.map h).trans (γeq y)))
  have γlit (j : Fin (d+1)) : literal (fun u => γ u j) := by
    have he (x) : γ x j=J.map x (C.coord j) := by rw [← γeq,C.axis]
    simpa only [he] using J.form (C.coord j)
  have γpar (u) : s*parity (γ u)=w*parity u := by
    have h := hC.1 (γ u)
    rw [γeq] at h
    have hzero : G (J.map u)=0 := (he _).resolve_left (hne u)
    change F (J.map u)+G (J.map u)=s*parity (γ u) at h
    rw [hzero,add_zero] at h
    exact h.symm.trans (hJ.1 u)
  have γzero (u) : g u=false ↔ ∃ v, γ v=u := by
    constructor
    · intro h
      have hn : F (C.map u)≠0 := by simpa [g] using h
      obtain ⟨x,hx⟩ := (hJ.2 _).mp (mem_supp.mpr hn)
      exact ⟨x,C.inj ((γeq x).trans hx)⟩
    · rintro ⟨x,rfl⟩
      simp [g,γeq,hne]
  have constant : ∃ j : Fin (d+1), ∃ b, ∀ u, γ u j=b := by
    by_contra hc
    have hlit (j : Fin (d+1)) : ∃ k : Fin d, ∃ b : Bool, ∀ u, γ u j=lit k b u :=
      (γlit j).resolve_left (fun ⟨b,hb⟩ => hc ⟨j,b,hb⟩)
    let pick (j : Fin (d+1)) : Fin d := (hlit j).choose
    let flip (j : Fin (d+1)) : Bool := (hlit j).choose_spec.choose
    have prop (j : Fin (d+1)) (u : Word (Fin d)) : γ u j=lit (pick j) (flip j) u :=
      (hlit j).choose_spec.choose_spec u
    let z : Word (Fin d) := fun _ => false
    let y : Word (Fin d) := fun _ => true
    have hParity0 : parity z=1 := by simp [z,parity,sign]
    have hParity1 : parity y=(-1:ℤ)^d := by simp [y,parity,sign]
    have changeSign (j) : sign (γ y j)= -sign (γ z j) := by
      rw [prop,prop]
      cases h : flip j <;> simp [lit,y,z,h,sign]
    have hp : parity (γ y)=(-1:ℤ)^(d+1)*parity (γ z) := by
      unfold parity
      calc
        (∏ i, sign (γ y i)) = ∏ i, (-1:ℤ)*sign (γ z i) := by
          apply Finset.prod_congr rfl
          intro j _
          rw [changeSign j,neg_one_mul]
        _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have h0' := γpar z
    have h1' := γpar y
    rw [hParity0,mul_one] at h0'
    rw [hp,hParity1,pow_succ] at h1'
    have hh : (w*(-1:ℤ)^d) * (-1) = w*(-1:ℤ)^d := by
      calc
        _ = s*(((-1:ℤ)^d*(-1))*parity (γ z)) := by rw [← h0']; ring
        _ = _ := h1'
    have hn : w*(-1:ℤ)^d≠0 := mul_ne_zero hw (pow_ne_zero _ (by decide))
    apply hn
    linarith
  obtain ⟨j,b,hj⟩ := constant
  have hvall (u : Word (Fin (d+1))) : g u=false ↔ u j=b := by
    constructor
    · intro h
      obtain ⟨z,rfl⟩ := (γzero u).mp h
      exact hj z
    · intro he
      let A := (Finset.univ : Finset (Word (Fin (d+1)))).filter (fun u => u j=b)
      let B := Finset.univ.image γ
      have hs : B⊆A := by
        intro x hx
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
        simp [A,hj]
      have hA : A.card=2^d := by
        rw [← Fintype.card_coe]
        let e : ↥A ≃ Word {k : Fin (d+1) // k≠j} :=
          ⟨fun u k => u.val k.val,fun w => ⟨embedWord j b w,by simp [A,emb_self]⟩,
            fun u => by
              apply Subtype.ext
              have hu : u.val j=b := (Finset.mem_filter.mp u.property).2
              funext k
              by_cases hk : k=j <;> simp [embedWord,hk,hu],
            fun w => funext (emb_other _ _ _)⟩
        rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_bool,Fintype.card_subtype_compl,
          Fintype.card_subtype_eq,Fintype.card_fin]
        simp
      have hB : B.card=2^d := by simp only [B,Finset.card_image_of_injective _ γinj,Finset.card_univ,
        Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
      have hé : B=A := Finset.eq_of_subset_of_card_le hs (by rw [hA,hB])
      have hu' : u∈B := by rw [hé]; simp [A,he]
      obtain ⟨v,_,hve⟩ := Finset.mem_image.mp hu'
      exact (γzero u).mpr ⟨v,hve⟩
  have hg : literal g := by
    refine Or.inr ⟨j,b,fun u => ?_⟩
    have he := hvall u
    cases hb : b <;> cases hu : u j <;> cases hg : g u <;> simp_all [lit]
  let X := glue a C g hg
  exact ⟨X,s,s0,⟨eval,hCond⟩⟩

private def V (d : ℕ) {α : Type} [Fintype α] [DecidableEq α] (f : Word α → ℤ) : Prop :=
  ∀ S : Finset α, S.card < d → ∀ p, sectionSum f S p=0

private theorem min_support (d : ℕ) :
    ∀ {α : Type} [Fintype α] [DecidableEq α] {f : Word α → ℤ},
      V d f → f≠0 → 2^d≤(supp f).card := by
  induction d with
  | zero =>
    intro α _ _ f _ hne
    have hs : (supp f).Nonempty := by
      by_contra hn
      exact hne (funext fun x => Classical.byContradiction (fun he => hn ⟨x,mem_supp.mpr he⟩))
    simpa using Finset.card_pos.mpr hs
  | succ d ih =>
    intro α _ _ f hf hne
    have h : vanish d f := fun S hs p => hf S (Nat.lt_succ_of_le hs) p
    obtain ⟨a,h0,h1⟩ := has_split h hne
    have hh (b : Bool) : V d (fiber f a b) := by
      intro S hs p
      have ha : vanish (S.card+1) f := fun T ht q => h T (ht.trans (Nat.succ_le_of_lt hs)) q
      exact fiber_vanish ha a b S le_rfl p
    have h0' := ih (hh false) h0
    have h1' := ih (hh true) h1
    rw [support_split f a,pow_succ]
    omega

private theorem class_dim (p : ℕ) :
    ∀ {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {f : Word α → ℤ},
      Fintype.card α=p → V d f → f≠0 → (supp f).card=2^d →
      ∃ C : Cube α d, ∃ s : ℤ, s≠0 ∧ reps C f s := by
  classical
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro α _ _ d f hp hf hne hcard
    cases d with
    | zero =>
      obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (by simpa using hcard)
      let C : Cube α 0 :=
        ⟨fun _ => z,Fin.elim0,fun _ j => j.elim0,fun a => Or.inl ⟨z a,fun _ => rfl⟩⟩
      have hn : f z≠0 := mem_supp.mp (by simp [hz])
      refine ⟨C,f z,hn,⟨fun u => ?_,fun x => ?_⟩⟩
      · simp [C,parity]
      · rw [hz]
        constructor
        · intro h
          exact ⟨Fin.elim0,(Finset.mem_singleton.mp h).symm⟩
        · rintro ⟨u,hu⟩
          exact Finset.mem_singleton.mpr hu.symm
    | succ d =>
      have hv : vanish d f := fun S hs q => hf S (Nat.lt_succ_of_le hs) q
      obtain ⟨a,h0,h1⟩ := has_split hv hne
      have small : Fintype.card {i : α // i≠a} < p := by
        rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,hp]
        have hp0 : 0 < p := hp ▸ Fintype.card_pos_iff.mpr ⟨a⟩
        omega
      have hF (b : Bool) : V d (fiber f a b) := by
        intro S hs q
        have hv' : vanish (S.card+1) f := fun T ht p => hv T (ht.trans (Nat.succ_le_of_lt hs)) p
        exact fiber_vanish hv' a b S le_rfl q
      have hvM : V (d+1) (fun x => fiber f a false x+fiber f a true x) :=
        fun S hs q => marg_vanish hv a S (Nat.le_of_lt_succ hs) q
      have hcount := support_split f a
      rw [hcard,pow_succ] at hcount
      have h0c : (supp (fiber f a false)).card=2^d := by
        have h0' := min_support d (hF false) h0
        have h1' := min_support d (hF true) h1
        omega
      have h1c : (supp (fiber f a true)).card=2^d := by omega
      obtain ⟨J,w,hw,hJ⟩ := ih _ small rfl (hF false) h0 h0c
      let M (u : Word {i : α // i≠a}) := fiber f a false u+fiber f a true u
      by_cases hz : M=0
      · have hneg (u) : fiber f a true u= -fiber f a false u := by
          have he := congrFun hz u
          change fiber f a false u+fiber f a true u=0 at he
          linarith
        exact ⟨liftCube a J,w,hw,split_reps a hJ hneg⟩
      · let A := supp (fiber f a false)
        let B := supp (fiber f a true)
        have hs : supp M⊆A∪B := by
          intro u hu
          by_contra hn
          have h0' : fiber f a false u=0 := Classical.byContradiction (fun he =>
            hn (Finset.mem_union_left _ (mem_supp.mpr he)))
          have h1' : fiber f a true u=0 := Classical.byContradiction (fun he =>
            hn (Finset.mem_union_right _ (mem_supp.mpr he)))
          exact (mem_supp.mp hu) (by simp [M,h0',h1'])
        have hc₀ := min_support (d+1) hvM hz
        have hsum : A.card+B.card=2^(d+1) := by change _+_= _; rw [h0c,h1c,pow_succ]; omega
        have he : (supp M).card=2^(d+1) := le_antisymm
          ((Finset.card_le_card hs).trans ((Finset.card_union_le A B).trans_eq hsum)) hc₀
        have hle : A.card+B.card ≤ (A∪B).card := by
          rw [hsum,←he]
          exact Finset.card_le_card hs
        have hd : Disjoint A B := Finset.card_union_eq_card_add_card.mp
          (le_antisymm (Finset.card_union_le A B) hle)
        have hp (u) : fiber f a false u=0 ∨ fiber f a true u=0 := by
          by_contra! hn
          exact Finset.disjoint_left.mp hd (mem_supp.mpr hn.1) (mem_supp.mpr hn.2)
        obtain ⟨C,s,hs,hC⟩ := ih _ small rfl hvM hz he
        exact assemble a f C s hs hC hp J w hw hJ

private noncomputable def pull {α : Type} [DecidableEq α] {d : ℕ}
    (C : Word (Fin d) → Word α) (S : Finset α) (p : Word α) : Finset (Word (Fin d)) := by
  classical
  exact Finset.univ.filter (fun u => matchAt (C u) p S)

private theorem mem_pull {α : Type} [DecidableEq α] {d : ℕ} {C : Word (Fin d) → Word α}
    {S : Finset α} {p : Word α} {u : Word (Fin d)} :
    u∈pull C S p ↔ matchAt (C u) p S := by simp [pull]

private theorem parity_sum {d : ℕ} (L : Finset (Word (Fin d))) (B : Finset (Fin d))
    (p : Word (Fin d)) (h : ∀ u, u∈L ↔ matchAt u p B) :
    (∑ u ∈ L, parity u)≠0 ↔ L.card=1 := by
  classical
  by_cases hB : B=Finset.univ
  · have hh : L={p} := by ext u; simp [h,hB,matchAt,funext_iff]
    rw [hh,Finset.card_singleton,Finset.sum_singleton]
    have hp := parity_unit p
    constructor
    · exact fun _ => rfl
    · intro _ he
      simp [he] at hp
  · have hex : ∃ j : Fin d, j∉B := by
      by_contra! he
      exact hB (Finset.eq_univ_of_forall he)
    obtain ⟨j,hj⟩ := hex
    let flip (u : Word (Fin d)) := Function.update u j (!(u j))
    have hInv : Function.Involutive flip := by
      intro u
      funext k
      by_cases hk : k=j <;> simp [flip,hk]
    have hmem (u : Word (Fin d)) : flip u∈L ↔ u∈L := by
      rw [h,h]
      constructor <;> intro he a ha
      · have hne : a≠j := fun he => hj (he ▸ ha)
        simpa [flip,Function.update_of_ne hne] using he a ha
      · have hne : a≠j := fun he => hj (he ▸ ha)
        simpa [flip,Function.update_of_ne hne] using he a ha
    have hneg (u : Word (Fin d)) : parity (flip u)= -parity u := by
      let K := (Finset.univ : Finset (Fin d)).erase j
      have hh (f : Word (Fin d)) : parity f = (∏ k ∈ K, sign (f k))*sign (f j) :=
        (Finset.prod_erase_mul (s:=Finset.univ) (fun k => sign (f k)) (Finset.mem_univ j)).symm
      have hR : (∏ k ∈ K, sign (flip u k))=∏ k ∈ K, sign (u k) := by
        apply Finset.prod_congr rfl
        intro k hk
        simp [flip,Function.update_of_ne ((Finset.mem_erase.mp hk).1)]
      rw [hh (flip u),hh u,hR]
      have hS : sign (flip u j) = -sign (u j) := by cases he : u j <;> simp [flip,he,sign]
      rw [hS,mul_neg]
    have hsum : (∑ u ∈ L, parity (flip u))=∑ u ∈ L, parity u := by
      apply Finset.sum_bij (fun u _ => flip u)
      · intro u hu; exact (hmem u).mpr hu
      · intro u _ v _ he; exact hInv.injective he
      · intro u hu; exact ⟨flip u,(hmem u).mpr hu,hInv u⟩
      · intros; rfl
    simp only [hneg,Finset.sum_neg_distrib] at hsum
    have hzero : (∑ u ∈ L, parity u)=0 := by linarith
    have hcard : L.card≠1 := by
      intro hs
      obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hs
      rw [hu,Finset.sum_singleton] at hzero
      have hp := parity_unit u
      simp [hzero] at hp
    simp [hzero,hcard]

private theorem small_sum {α : Type} [DecidableEq α] {d : ℕ}
    (C : Word (Fin d) → Word α) (hC : ∀ a, literal (fun u => C u a))
    (S : Finset α) (p : Word α) :
    ((∑ u ∈ pull C S p, parity u)≠0 ↔ (pull C S p).card=1) ∧
    (S.card < d → (∑ u ∈ pull C S p, parity u)=0) := by
  classical
  by_cases h : (pull C S p).Nonempty
  · obtain ⟨u,hu⟩ := h
    let I : ↥S → Option (Fin d) := fun a =>
      if h : ∃ b : Bool, ∀ u, C u a.val=b then none
      else some ((hC a.val).resolve_left h).choose
    have law (a : ↥S) (v : Word (Fin d)) :
        C v a.val=C u a.val ↔ ∀ i, I a=some i → v i=u i := by
      by_cases he : ∃ b : Bool, ∀ v, C v a.val=b
      · obtain ⟨b,hb⟩ := he
        simp [I,show ∃ b : Bool, ∀ v, C v a.val=b from ⟨b,hb⟩,hb]
      · have hex := (hC a.val).resolve_left he
        let j := hex.choose
        obtain ⟨b,hb⟩ := hex.choose_spec
        have hh : I a=some j := by
          unfold I
          rw [dite_eq_right he]
        have h1 : C v a.val=lit j b v := hb v
        have h2 : C u a.val=lit j b u := hb u
        rw [hh]
        rw [h1,h2]
        simp only [Option.some.injEq,forall_eq',lit]
        cases b <;> cases hv : v j <;> cases hw : u j <;> decide
    let B := (Finset.univ : Finset (Fin d)).filter (fun i => ∃ a : ↥S, I a=some i)
    have hs (v : Word (Fin d)) : v∈pull C S p ↔ matchAt v u B := by
      have hU := mem_pull.mp hu
      constructor
      · intro h j hj
        obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hj).2
        exact (law a v).mp ((mem_pull.mp h a.val a.property).trans (hU _ a.property).symm) _ ha
      · intro h
        apply mem_pull.mpr
        intro a ha
        refine ((law ⟨a,ha⟩ v).mpr (fun j hj => h j ?_)).trans (hU a ha)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨⟨a,ha⟩,hj⟩⟩
    have hcard : B.card≤S.card := by
      let C := (Finset.univ : Finset ↥S).image I
      have hh : B.image some⊆C := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩
      have hh' := (Finset.card_le_card hh).trans Finset.card_image_le
      simpa only [Finset.card_image_of_injective _ (Option.some_injective _),Finset.card_univ,Fintype.card_coe] using hh'
    refine ⟨parity_sum _ B u hs,fun hds => ?_⟩
    by_contra! hn
    have hh : (pull C S p).card=1 := (parity_sum _ B u hs).mp hn
    have he : B≠Finset.univ := fun hEq => by rw [hEq,Finset.card_univ,Fintype.card_fin] at hcard; omega
    obtain ⟨j,hj⟩ : ∃ j : Fin d, j∉B := Classical.byContradiction (fun hn =>
      he (Finset.eq_univ_of_forall (fun j => Classical.byContradiction (fun h => hn ⟨j,h⟩))))
    have ha : Function.update u j (!(u j))∈pull C S p := (hs _).mpr (fun k hk =>
      Function.update_of_ne (fun hh : k=j => hj (hh ▸ hk)) _ _)
    have eq := Finset.card_le_one_iff.mp hh.le ha hu
    have he' := congrFun eq j
    cases hv : u j <;> simp [hv] at he'
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he]

private abbrev Mask (p : ℕ) := Finset (Fin p)
private abbrev Probe (p : ℕ) := Mask p × Mask p

private noncomputable def pins {p : ℕ} (a : Probe p) : Mask p :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  a.1 ∪ a.2

private noncomputable def decodeMask {α : Type} [Fintype α] [DecidableEq α] (w : Word α) : Finset α :=
  Finset.univ.filter (fun a => w a=true)

private noncomputable def masks (p : ℕ) : Mask p ≃ Word (Fin p) :=
  ⟨fun M a => decide (a∈M),decodeMask,
    fun M => by ext a; simp [decodeMask],
    fun w => by funext a; cases h : w a <;> simp [decodeMask,h]⟩

private theorem mask_mem (p : ℕ) (M : Mask p) (a : Fin p) :
    masks p M a=true ↔ a∈M := by simp [masks]

private theorem mask_pull {p d : ℕ} (φ : Mask d → Mask p) (a : Probe p) :
    ∀ w : Word (Fin d), Disjoint a.1 a.2 →
      (matchAt (masks p (φ ((masks d).symm w))) (masks p a.1) (pins a) ↔
      a.1⊆φ ((masks d).symm w) ∧ Disjoint a.2 (φ ((masks d).symm w))) := by
  intro w hd
  let U := φ ((masks d).symm w)
  have hm (i : Fin p) : masks p U i=true ↔ i∈U := mask_mem _ _ _
  have ha (i : Fin p) : masks p a.1 i=true ↔ i∈a.1 := mask_mem _ _ _
  have hu (i : Fin p) : i∈pins a ↔ i∈a.1 ∨ i∈a.2 := by simp [pins]
  constructor
  · intro h
    refine ⟨fun i hi => (hm i).mp ((h i ((hu i).mpr (Or.inl hi))).trans ((ha i).mpr hi)),?_⟩
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hE := h i ((hu i).mpr (Or.inr hi))
    exact (Finset.disjoint_left.mp hd) ((ha i).mp (hE.symm.trans ((hm i).mpr hj))) hi
  · intro h i hi
    rcases (hu i).mp hi with h1|h2
    · exact ((hm i).mpr (h.1 h1)).trans ((ha i).mpr h1).symm
    · have hx : masks p U i=false := Bool.eq_false_iff.mpr (fun h' =>
        (Finset.disjoint_left.mp h.2) h2 ((hm i).mp h'))
      have hy : masks p a.1 i=false := Bool.eq_false_iff.mpr (fun h' =>
        (Finset.disjoint_left.mp hd) ((ha i).mp h') h2)
      exact hx.trans hy.symm

private noncomputable def diff {p : ℕ} (f g : Mask p → ℕ) : Word (Fin p) → ℤ :=
  fun x => (f ((masks p).symm x):ℤ)-(g ((masks p).symm x):ℤ)

private abbrev hit {p : ℕ} (a : Probe p) (X : Mask p) : Prop := a.1⊆X ∧ Disjoint a.2 X

private noncomputable def ans {p : ℕ} (f : Mask p → ℕ) (a : Probe p) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (Finset.univ.filter (hit a)).sum f

private noncomputable def tableSupp {p : ℕ} (f : Mask p → ℕ) : Finset (Mask p) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun X => f X≠0)

private theorem table_mem {p : ℕ} {f : Mask p → ℕ} {X : Mask p} :
    X∈tableSupp f ↔ f X≠0 := by simp [tableSupp]

private def sparse {p : ℕ} (t : ℕ) (W : Finset (Mask p)) (f : Mask p → ℕ) : Prop :=
  tableSupp f⊆W ∧ (tableSupp f).card≤2^t

private def trusted {p : ℕ} (t : ℕ) (f g : Mask p → ℕ) : Prop :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ a : Probe p, Disjoint a.1 a.2 → (pins a).card≤t → ans f a=ans g a

private theorem ans_sum {p : ℕ} (a : Probe p) (hd : Disjoint a.1 a.2) (f g : Mask p → ℕ) :
    (ans f a : ℤ)-(ans g a : ℤ)=sectionSum (diff f g) (pins a) (masks p a.1) := by
  classical
  have hm (U : Mask p) : matchAt (masks p U) (masks p a.1) (pins a) ↔ hit a U := by
    have h := mask_pull (fun M : Mask p => M) a (masks p U) hd
    simpa only [Equiv.symm_apply_apply,hit] using h
  unfold sectionSum
  let F (w : Word (Fin p)) :=
    @ite ℤ (matchAt w (masks p a.1) (pins a)) (Classical.propDecidable _) (diff f g w) 0
  have hF := (masks p).sum_comp F
  change _=∑ w, F w
  rw [← hF]
  unfold ans
  simp only [F,diff,Equiv.symm_apply_apply,Nat.cast_sum,← Finset.sum_sub_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro U hU
  by_cases h : hit a U
  · have hh := (hm U).mpr h
    simp only [ite_eq_left h,ite_eq_left hh]
  · have hh : ¬matchAt (masks p U) (masks p a.1) (pins a) := fun hh => h ((hm U).mp hh)
    simp only [ite_eq_right h,ite_eq_right hh,Nat.cast_zero,sub_zero]

private theorem trusted_vanish {p t : ℕ} {f g : Mask p → ℕ} (h : trusted t f g) : V (t+1) (diff f g) := by
  intro S hS w
  classical
  let a : Probe p := (S.filter (fun i => w i=true), S.filter (fun i => w i≠true))
  have du : Disjoint a.1 a.2 := by
    apply Finset.disjoint_left.mpr
    intro i h1 h2
    exact (Finset.mem_filter.mp h2).2 ((Finset.mem_filter.mp h1).2)
  have hu : pins a=S := by
    ext i
    cases he : w i <;> simp [pins,a,he,Finset.mem_filter]
  have hp (x : Word (Fin p)) : matchAt x w S ↔ matchAt x (masks p a.1) (pins a) := by
    rw [hu]
    have hh (i : Fin p) (hi : i∈S) : masks p a.1 i=w i := by
      apply Bool.eq_iff_iff.mpr
      rw [mask_mem]
      simp [a,hi]
    exact ⟨fun h i hi => (h i hi).trans (hh i hi).symm,fun h i hi => (h i hi).trans (hh i hi)⟩
  have hh := ans_sum a du f g
  have he : ans f a=ans g a := h a du (by rw [hu]; exact Nat.le_of_lt_succ hS)
  rw [he,sub_self] at hh
  unfold sectionSum at hh ⊢
  convert hh.symm using 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : matchAt x w S
  · rw [ite_eq_left hx,ite_eq_left ((hp x).mp hx)]
  · rw [ite_eq_right hx,ite_eq_right (fun h => hx ((hp x).mpr h))]

private theorem word_count {p d : ℕ} (C : Word (Fin d) → Word (Fin p)) (a : Probe p)
    (hd : Disjoint a.1 a.2) (T : Finset (Word (Fin d))) (hT : ∀ u, u∈T ↔ matchAt (C u) (masks p a.1) (pins a)) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    T.card =
      (Finset.univ.filter (fun U : Mask d => hit a ((masks p).symm (C (masks d U))))).card := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  have he (u : Word (Fin d)) :
      u∈T ↔ hit a ((masks p).symm (C u)) := by
    rw [hT]
    have h := mask_pull (fun (M : Mask d) => (masks p).symm (C (masks d M))) a u hd
    simpa only [Equiv.apply_symm_apply,hit] using h
  apply Finset.card_bij (fun u _ => (masks d).symm u)
  · intro u hu
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Equiv.apply_symm_apply] using (he u).mp hu
  · intro u _ v _ hh
    exact (masks d).symm.injective hh
  · intro U hU
    refine ⟨masks d U,(he _).mpr (Finset.mem_filter.mp hU).2,(masks d).symm_apply_apply U⟩

private theorem rep_sum {p d : ℕ} (C : Word (Fin d) → Word (Fin p)) (hC : Function.Injective C)
    (f : Word (Fin p) → ℤ) (s : ℤ)
    (he : ∀ u, f (C u)=s*parity u) (hn : ∀ x, f x≠0 → ∃ u, C u=x) (S : Mask p) (patt : Word (Fin p)) :
    sectionSum f S patt = s*(∑ u ∈ pull C S patt, parity u) := by
  classical
  unfold sectionSum
  have hm : (∑ x : Word (Fin p), if matchAt x patt S then f x else 0) =
      ∑ x ∈ (Finset.univ : Finset (Word (Fin d))).image C, if matchAt x patt S then f x else 0 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have h0 : f x=0 := by
      by_contra h'
      obtain ⟨u,rfl⟩ := hn x h'
      exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    simp [h0]
  rw [hm,Finset.sum_image (fun _ _ _ _ he => hC he),Finset.mul_sum,pull,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : matchAt (C u) patt S
  · rw [ite_eq_left h,ite_eq_left h,he]
  · rw [ite_eq_right h,ite_eq_right h]

private def cubeMask {p d : ℕ} (W : Finset (Mask p)) (φ : Mask d → Mask p) : Prop :=
  Function.Injective φ ∧ (∀ U, φ U ∈ W) ∧
  ∀ i : Fin p, (∀ U, i∉φ U) ∨ (∀ U, i∈φ U) ∨
    ∃ j : Fin d, (∀ U, i∈φ U ↔ j∈U) ∨ (∀ U, i∈φ U ↔ j∉U)

private theorem cube_lit {p d : ℕ} {W : Finset (Mask p)} {φ : Mask d → Mask p} (h : cubeMask W φ) :
    ∀ a, literal (fun u => masks p (φ ((masks d).symm u)) a) := by
  intro a
  rcases h.2.2 a with h0|h1|⟨j,hj|hj⟩
  · exact Or.inl ⟨false,fun u => Bool.eq_false_iff.mpr (fun he => h0 _ ((mask_mem _ _ _).mp he))⟩
  · exact Or.inl ⟨true,fun u => (mask_mem _ _ _).mpr (h1 _)⟩
  · refine Or.inr ⟨j,false,fun u => Bool.eq_iff_iff.mpr ?_⟩
    simp only [lit,Bool.xor_false,mask_mem]
    have he := mask_mem d ((masks d).symm u) j
    rw [Equiv.apply_symm_apply] at he
    exact (hj _).trans he.symm
  · refine Or.inr ⟨j,true,fun u => Bool.eq_iff_iff.mpr ?_⟩
    simp only [lit,Bool.xor_true,Bool.not_eq_true',mask_mem]
    have he := mask_mem d ((masks d).symm u) j
    rw [Equiv.apply_symm_apply] at he
    rw [hj]
    cases h' : u j <;> simp_all

private theorem rep_cube {p d : ℕ} (C : Cube (Fin p) d) (W : Finset (Mask p))
    (hi : ∀ u, (masks p).symm (C.map u)∈W) :
    cubeMask W (fun U => (masks p).symm (C.map (masks d U))) := by
  refine ⟨(masks p).symm.injective.comp (C.inj.comp (masks d).injective),fun U => hi _,fun a => ?_⟩
  rcases C.form a with ⟨b,h⟩|⟨j,b,h⟩
  · change ∀ u, C.map u a=b at h
    cases b
    · exact Or.inl (fun U he => by
        have hh := (mask_mem p ((masks p).symm (C.map (masks d U))) a).mpr he
        rw [Equiv.apply_symm_apply,h] at hh
        contradiction)
    · exact Or.inr (Or.inl (fun U => (mask_mem _ _ _).mp (by rw [Equiv.apply_symm_apply,h])))
  · change ∀ u, C.map u a=lit j b u at h
    refine Or.inr (Or.inr ⟨j,?_⟩)
    cases b
    · left
      intro U
      have he := mask_mem p ((masks p).symm (C.map (masks d U))) a
      rw [Equiv.apply_symm_apply,h] at he
      exact he.symm.trans (by simpa [lit] using mask_mem d U j)
    · right
      intro U
      have he := mask_mem p ((masks p).symm (C.map (masks d U))) a
      rw [Equiv.apply_symm_apply,h] at he
      rw [← he]
      by_cases h' : j∈U <;> simp [lit,masks,h']

private noncomputable def diffBank {p N : ℕ} (f g : Mask p → ℕ) (bank : Fin N → Probe p) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun i => ans f (bank i)≠ans g (bank i))

private noncomputable def kept {p d : ℕ} (a : Probe p) (φ : Mask d → Mask p) : Finset (Mask d) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun U => hit a (φ U))

private theorem kept_mem {p d : ℕ} {a : Probe p} {φ : Mask d → Mask p} {U : Mask d} :
    U∈kept a φ ↔ hit a (φ U) := by simp [kept]

private noncomputable def goodBank {p N d : ℕ} (φ : Mask d → Mask p) (bank : Fin N → Probe p) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun i => (kept (bank i) φ).card=1)

private theorem kept_count {p d : ℕ} (C : Word (Fin d) → Word (Fin p)) (a : Probe p)
    (hd : Disjoint a.1 a.2) (T : Finset (Word (Fin d))) (hT : ∀ u, u∈T ↔ matchAt (C u) (masks p a.1) (pins a))
    (φ : Mask d → Mask p) (hφ : ∀ U, (masks p).symm (C (masks d U))=φ U) :
    T.card=(kept a φ).card := by
  have h := word_count C a hd T hT
  rw [h]
  congr 1
  ext U
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,kept_mem,hφ]

private theorem parity_pm {e : ℕ} (u : Word (Fin e)) : parity u=1 ∨ parity u= -1 := by
  have hh := parity_unit u
  have h : (parity u-1)*(parity u+1)=0 := by nlinarith
  rcases mul_eq_zero.mp h with h|h <;> omega

private theorem signed_count (t : ℕ) (c : ℤ) (hc : c=1 ∨ c= -1) :
    ((Finset.univ : Finset (Word (Fin (t+1)))).filter (fun u => parity u=c)).card=2^t := by
  classical
  let C := ((Finset.univ : Finset (Word (Fin (t+1)))).filter (fun u => parity u=c))
  let f (w : Word (Fin t)) : Word (Fin (t+1)) :=
    Fin.cases (decide (parity w≠c)) w
  have ht (w : Word (Fin t)) : parity (f w)=c := by
    rw [parity_split]
    change sign (decide (parity w≠c))*parity w=c
    rcases hc with h|h <;> rcases parity_pm w with h'|h' <;> simp [sign,h,h']
  have hC : C.card=Fintype.card (Word (Fin t)) := by
    symm
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun w _ => f w)
    · intro w _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht w⟩
    · intro u _ v _ h
      funext j
      exact congrFun h j.succ
    · intro w hw
      let z : Word (Fin t) := fun j => w j.succ
      refine ⟨z,Finset.mem_univ _,?_⟩
      have he := (Finset.mem_filter.mp hw).2
      rw [parity_split] at he
      funext j
      cases j using Fin.cases
      · change decide (parity z≠c)=w 0
        change sign (w 0)*parity z=c at he
        rcases hc with hc|hc <;> rcases parity_pm z with hz|hz <;> cases h : w 0 <;> simp_all [sign]
      · rfl
  simpa only [C,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using hC

private theorem make_tables {p t : ℕ} (W : Finset (Mask p)) (φ : Mask (t+1) → Mask p) (hc : cubeMask W φ) :
    ∃ f g : Mask p → ℕ, sparse t W f ∧ sparse t W g ∧ f≠g ∧
      trusted t f g ∧
      ∀ N (bank : Fin N → Probe p), (∀ i, Disjoint (bank i).1 (bank i).2) →
        diffBank f g bank=goodBank φ bank := by
  classical
  let e := t+1
  let Φ (u : Word (Fin e)) := φ ((masks e).symm u)
  let C (u : Word (Fin e)) := masks p (Φ u)
  have hΦ : Function.Injective Φ := hc.1.comp (masks e).symm.injective
  have hC : Function.Injective C := (masks p).injective.comp hΦ
  let A (c : ℤ) := (Finset.univ : Finset (Word (Fin e))).filter (fun u => parity u=c)
  let table (c : ℤ) (U : Mask p) : ℕ := if U∈(A c).image Φ then 1 else 0
  have ht (c : ℤ) : tableSupp (table c)=(A c).image Φ := by
    ext U
    rw [table_mem]
    change (if U∈(A c).image Φ then 1 else (0:ℕ))≠0 ↔ U∈(A c).image Φ
    by_cases h : U∈(A c).image Φ
    · rw [ite_eq_left h]
      exact ⟨fun _ => h,fun _ => by decide⟩
    · rw [ite_eq_right h]
      simp only [h,ne_self_iff_false]
  have hsp (c : ℤ) (hc' : c=1 ∨ c= -1) : sparse t W (table c) := by
    rw [sparse,ht]
    refine ⟨fun U h => ?_,?_⟩
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact hc.2.1 _
    · rw [Finset.card_image_of_injective _ hΦ]
      exact (signed_count t c hc').le
  have hm (c : ℤ) (u : Word (Fin e)) : Φ u∈(A c).image Φ ↔ parity u=c := by
    constructor
    · intro h
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h
      rw [hΦ he] at hv
      exact (Finset.mem_filter.mp hv).2
    · intro h
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  let f := table 1
  let g := table (-1)
  have hev (u : Word (Fin e)) : diff f g (C u)=1*parity u := by
    have hh (c : ℤ) : table c (Φ u)=if parity u=c then 1 else 0 := by
      unfold table
      by_cases h : parity u=c <;> simp [h,hm c u]
    change (f ((masks p).symm (masks p (Φ u))):ℤ)-(g ((masks p).symm (masks p (Φ u))):ℤ)=_
    rw [Equiv.symm_apply_apply,show f (Φ u)=_ from hh 1,show g (Φ u)=_ from hh (-1)]
    rcases parity_pm u with he|he <;> norm_num [he]
  have hnz (x : Word (Fin p)) : diff f g x≠0 → ∃ u, C u=x := by
    intro h
    by_contra! hh
    have no (c : ℤ) : (masks p).symm x∉(A c).image Φ := by
      intro h
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp h
      exact hh u (by simp [C,he])
    exact h (by simp only [diff,f,g,table,ite_eq_right (no 1),ite_eq_right (no (-1)),Nat.cast_zero,sub_zero])
  have hne : f≠g := by
    intro h
    have h0 := hev (fun _ => false)
    simp [diff,h,parity,sign] at h0
  have h1 (a : Probe p) (ha : Disjoint a.1 a.2) :
      (ans f a : ℤ)-(ans g a : ℤ) =
        ∑ u ∈ pull C (pins a) (masks p a.1), parity u := by
    rw [ans_sum a ha,rep_sum C hC _ 1 hev hnz,one_mul]
  have hcLit : ∀ a, literal (fun u => C u a) := cube_lit hc
  refine ⟨f,g,hsp 1 (Or.inl rfl),hsp (-1) (Or.inr rfl),hne,?_,?_⟩
  · intro a ha hsmall
    have hh := (small_sum C hcLit (pins a) (masks p a.1)).2 (Nat.lt_succ_of_le hsmall)
    have he := h1 a ha
    rw [hh,sub_eq_zero] at he
    exact_mod_cast he
  · intro N bank hd
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ext i
    simp only [diffBank,goodBank,Finset.mem_filter,Finset.mem_univ,true_and]
    have ha := h1 (bank i) (hd i)
    have hCast : ans f (bank i)≠ans g (bank i) ↔ ((ans f (bank i):ℤ)-(ans g (bank i):ℤ))≠0 := by
      have hh : ((ans f (bank i):ℤ)-(ans g (bank i):ℤ))=0 ↔ ans f (bank i)=ans g (bank i) :=
        sub_eq_zero.trans Int.ofNat_inj
      exact hh.not.symm
    rw [hCast,ha]
    have hCount := kept_count C (bank i) (hd i) (pull C (pins (bank i)) (masks p (bank i).1))
      (fun u => mem_pull) φ (fun U => by simp only [C,Φ,Equiv.symm_apply_apply])
    exact (small_sum C hcLit (pins (bank i)) (masks p (bank i).1)).1.trans
      (congrArg (fun v : ℕ => v=1) hCount).to_iff

private theorem diff_support {p : ℕ} (f g : Mask p → ℕ) :
    (supp (diff f g)).image (masks p).symm ⊆ tableSupp f ∪ tableSupp g := by
  classical
  intro X hX
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hX
  by_contra h
  have hf' : f ((masks p).symm x)=0 := Classical.byContradiction
    (fun hn => h (Finset.mem_union_left _ (table_mem.mpr hn)))
  have hg' : g ((masks p).symm x)=0 := Classical.byContradiction
    (fun hn => h (Finset.mem_union_right _ (table_mem.mpr hn)))
  exact (mem_supp.mp hx) (by simp [diff,hf',hg'])

private theorem diff_repr {p t : ℕ} (W : Finset (Mask p)) {f g : Mask p → ℕ}
    (hf : sparse t W f) (hg : sparse t W g) (hne : f≠g) (ht : trusted t f g) :
    ∃ C : Cube (Fin p) (t+1), ∃ s : ℤ, s≠0 ∧ reps C (diff f g) s := by
  classical
  let F := diff f g
  have hn : F≠0 := by
    intro h
    apply hne
    funext X
    have he := congrFun h (masks p X)
    change diff f g (masks p X)=0 at he
    simp only [diff,Equiv.symm_apply_apply,sub_eq_zero] at he
    exact_mod_cast he
  have hsub := diff_support f g
  have hcard : (supp F).card=2^(t+1) := by
    refine le_antisymm ?_ (min_support (t+1) (trusted_vanish ht) hn)
    rw [← Finset.card_image_of_injective _ (masks p).symm.injective]
    have he := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hBound := add_le_add hf.2 hg.2
    rw [pow_succ,Nat.mul_two]
    exact he.trans hBound
  exact class_dim p (Fintype.card_fin p) (trusted_vanish ht) hn hcard

private theorem repr_match {p t : ℕ} {f g : Mask p → ℕ}
    (C : Cube (Fin p) (t+1)) (s : ℤ) (hs : s≠0) (hRep : reps C (diff f g) s)
    (a : Probe p) (hd : Disjoint a.1 a.2) :
    ans f a≠ans g a ↔
      (kept a (fun U => (masks p).symm (C.map (masks (t+1) U)))).card=1 := by
  have hsupp (x : Word (Fin p)) (h : diff f g x≠0) :
      ∃ u : Word (Fin (t+1)), C.map u=x := by
    have hmem : x∈(@supp (Fin p) _ (instDecidableEqFin p) (diff f g)) :=
      (@mem_supp (Fin p) _ (instDecidableEqFin p) (diff f g) x).mpr h
    exact (hRep.2 x).mp hmem
  have h1 : (ans f a:ℤ)-(ans g a:ℤ) =
      s*(∑ u ∈ pull C.map (pins a) (masks p a.1), parity u) :=
    (ans_sum a hd f g).trans (rep_sum C.map C.inj (diff f g) s
      hRep.1 hsupp (pins a) (masks p a.1))
  have hCast : ans f a≠ans g a ↔ ((ans f a:ℤ)-(ans g a:ℤ))≠0 := by
    have hh : ((ans f a:ℤ)-(ans g a:ℤ))=0 ↔ ans f a=ans g a :=
      sub_eq_zero.trans Int.ofNat_inj
    exact hh.not.symm
  rw [hCast,h1,mul_ne_zero_iff]
  have hCount := kept_count C.map a hd (pull C.map (pins a) (masks p a.1))
    (fun u => mem_pull) (fun U => (masks p).symm (C.map (masks (t+1) U))) (fun _ => rfl)
  have hp := (small_sum C.map C.form (pins a) (masks p a.1)).1
  exact ⟨fun h => hCount ▸ hp.mp h.2,fun h => ⟨hs,hp.mpr (hCount.symm ▸ h)⟩⟩

private theorem extract_cube {p t N : ℕ} (W : Finset (Mask p)) (bank : Fin N → Probe p)
    (hd : ∀ i, Disjoint (bank i).1 (bank i).2) {f g : Mask p → ℕ}
    (hf : sparse t W f) (hg : sparse t W g) (hne : f≠g) (ht : trusted t f g) :
    ∃ φ : Mask (t+1) → Mask p, cubeMask W φ ∧ diffBank f g bank=goodBank φ bank := by
  classical
  obtain ⟨C,s,hs,hRep⟩ := diff_repr W hf hg hne ht
  let φ (U : Mask (t+1)) := (masks p).symm (C.map (masks (t+1) U))
  have hW (u : Word (Fin (t+1))) : (masks p).symm (C.map u)∈W := by
    have hh := diff_support f g (Finset.mem_image_of_mem _ ((hRep.2 _).mpr ⟨u,rfl⟩))
    rcases Finset.mem_union.mp hh with h|h
    · exact hf.1 h
    · exact hg.1 h
  refine ⟨φ,rep_cube C W hW,?_⟩
  ext i
  simp only [diffBank,goodBank,Finset.mem_filter,Finset.mem_univ,true_and]
  exact repr_match C s hs hRep (bank i) (hd i)

private theorem solve {p t N d : ℕ} (W : Finset (Mask p)) (bank : Fin N → Probe p)
    (hd : ∀ i, Disjoint (bank i).1 (bank i).2) :
    (∀ f g : Mask p → ℕ, sparse t W f → sparse t W g → f≠g → trusted t f g → d≤(diffBank f g bank).card) ↔
      (∀ φ : Mask (t+1) → Mask p, cubeMask W φ → d≤(goodBank φ bank).card) := by
  constructor
  · intro h φ hφ
    obtain ⟨f,g,hf,hg,hne,ht,he⟩ := make_tables W φ hφ
    rw [← he N bank hd]
    exact h f g hf hg hne ht
  · intro h f g hf hg he ht
    obtain ⟨φ,hφ,heq⟩ := extract_cube W bank hd hf hg he ht
    rw [heq]
    exact h φ hφ

end PEqualNP.Outside.L_lib_1789_aux

theorem PEqualNP.Outside.L_lib_1789 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p t N d : Nat),
let Mask := Finset (Fin p)
  let Bit := Finset (Fin (t+1))
  let Probe := Mask × Mask
  let hit := fun (a : Probe) (X : Mask) => a.1 ⊆ X ∧ Disjoint a.2 X
  let ans := fun (f : Mask → Nat) (a : Probe) => (Finset.univ.filter (hit a)).sum f
  ∀ (W : Finset Mask) (bank : Fin N → Probe),
(∀ i, Disjoint (bank i).1 (bank i).2) →
let sparse := fun (f : Mask → Nat) =>
  let supp := Finset.univ.filter (fun X => f X ≠ 0)
  supp ⊆ W ∧ supp.card ≤ 2^t
  let cube := fun (φ : Bit → Mask) => Function.Injective φ ∧ (∀ U, φ U ∈ W) ∧
  ∀ i : Fin p, (∀ U, i ∉ φ U) ∨ (∀ U, i ∈ φ U) ∨
    ∃ j : Fin (t+1), (∀ U, i ∈ φ U ↔ j ∈ U) ∨ (∀ U, i ∈ φ U ↔ j ∉ U)
  (∀ f g : Mask → Nat, sparse f → sparse g → f ≠ g →
  (∀ a : Probe, Disjoint a.1 a.2 → (a.1 ∪ a.2).card ≤ t → ans f a = ans g a) →
  d ≤ (Finset.univ.filter (fun i => ans f (bank i) ≠ ans g (bank i))).card) ↔
(∀ φ : Bit → Mask, cube φ →
  d ≤ (Finset.univ.filter (fun i =>
    (Finset.univ.filter (fun U => hit (bank i) (φ U))).card = 1)).card) := by
  dsimp only
  intro p t N d W bank hd
  have hh := L_lib_1789_aux.solve (t:=t) (d:=d) W bank hd
  simp only [L_lib_1789_aux.sparse,L_lib_1789_aux.tableSupp,L_lib_1789_aux.trusted,L_lib_1789_aux.ans,
    L_lib_1789_aux.hit,L_lib_1789_aux.diffBank,L_lib_1789_aux.goodBank,L_lib_1789_aux.kept,
    L_lib_1789_aux.cubeMask,L_lib_1789_aux.pins] at hh
  convert hh using 0 <;> congr! 20
