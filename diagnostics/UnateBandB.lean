import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_737

universe u v
variable {X : Type u} {Z : Type v}

private def Owned (f : X → X → Bool) :=
  (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y)

private def Game (W : X → X → Z → Prop) : ℕ → (X → X → Prop) → Prop
  | 0, G => ∃ z, ∀ x y, G x y → W x y z
  | k+1, G => ∃ f, Owned f ∧ ∀ b, Game W k (fun x y => G x y ∧ f x y = b)

private theorem weaken {W : X → X → Z → Prop} {k : ℕ} {G G' : X → X → Prop}
    (h : ∀ x y, G' x y → G x y) (p : Game W k G) : Game W k G' := by
  induction k generalizing G G' with
  | zero =>
    obtain ⟨z, hz⟩ := p
    exact ⟨z, fun x y h' => hz x y (h x y h')⟩
  | succ k ih =>
    obtain ⟨f, hf, p⟩ := p
    exact ⟨f, hf, fun b => ih (fun x y hx => ⟨h x y hx.1, hx.2⟩) (p b)⟩

private theorem bitQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (f : X → X → Bool) (hf : Owned f)
    (cont : ∀ b, Game W k (fun x y => G x y ∧ f x y = b)) :
    Game W (k+1) G := ⟨f, hf, cont⟩

private theorem numQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (a : ℕ) (f : X → X → ℕ)
    (hf : (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y))
    (bound : ∀ x y, G x y → f x y < 2^a)
    (cont : ∀ r, Game W k (fun x y => G x y ∧ f x y = r)) : Game W (k+a) G := by
  induction a generalizing G f with
  | zero =>
    exact weaken (fun x y h => ⟨h, by have := bound x y h; simpa using this⟩) (cont 0)
  | succ a ih =>
    apply bitQuery (fun x y => decide (f x y % 2 = 1))
    · rcases hf with h | h
      · left; intro x y y'; dsimp only; rw [h x y y']
      · right; intro x x' y; dsimp only; rw [h x x' y]
    intro b
    apply ih (f := fun x y => f x y / 2)
    · rcases hf with h | h
      · left; intro x y y'; rw [h x y y']
      · right; intro x x' y; rw [h x x' y]
    · intro x y hx
      have hh := bound x y hx.1
      rw [pow_succ] at hh
      omega
    · intro r
      apply weaken _ (cont (2*r + (if b then 1 else 0)))
      rintro x y ⟨⟨hg, hb⟩, hr⟩
      refine ⟨hg, ?_⟩
      change f x y / 2 = r at hr
      cases b <;> simp_all <;> omega

private def Local {d : ℕ} (τ : X → X → Fin d → Bool) :=
  ∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y', (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
    (∀ x x' y, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)

private theorem realize {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (p : Game W k G) : ∃ (τ : X → X → Fin k → Bool) (o : (Fin k → Bool) → Z),
      Local τ ∧ ∀ x y, G x y → W x y (o (τ x y)) := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨z, hz⟩ := p
    exact ⟨fun _ _ => Fin.elim0, fun _ => z, fun t => t.elim0, hz⟩
  | succ k ih =>
    obtain ⟨f, hf, hp⟩ := p
    choose τ o hloc hw using fun b => ih (hp b)
    let tr : X → X → Fin (k+1) → Bool := fun x y => Fin.cons (f x y) (τ (f x y) x y)
    refine ⟨tr, fun w => o (w 0) (Fin.tail w), ?_, ?_⟩
    · intro t
      refine Fin.cases ?_ (fun i => ?_) t
      · intro w
        rcases hf with h | h
        · exact Or.inl (fun x y y' _ _ => h x y y')
        · exact Or.inr (fun x x' y _ _ => h x x' y)
      · intro w
        have past {x y : X} (h : ∀ u < i.succ, tr x y u = w u) :
            f x y = w 0 ∧ ∀ u < i, τ (w 0) x y u = Fin.tail w u := by
          have he := h 0 (by simp)
          change f x y = w 0 at he
          refine ⟨he, fun u hu => ?_⟩
          simpa [tr, he, Fin.tail] using h u.succ (Fin.succ_lt_succ_iff.mpr hu)
        rcases hloc (w 0) i (Fin.tail w) with h | h
        · left
          intro x y y' h₁ h₂
          simpa [tr, (past h₁).1, (past h₂).1] using h x y y' (past h₁).2 (past h₂).2
        · right
          intro x x' y h₁ h₂
          simpa [tr, (past h₁).1, (past h₂).1] using h x x' y (past h₁).2 (past h₂).2
    · intro x y hg
      simpa [tr, Fin.tail] using hw (f x y) x y ⟨hg, rfl⟩




theorem selectedLiterals (n l g A B : ℕ) (cl : Fin A → Fin B → Finset (Fin n × Bool))
    (f : Finset (Fin n) → Prop) (X Y : Finset (Fin n) → Finset (Fin n)) (hn : 1≤n)
    (pos : ∀ x, x.card=l → f x → ∃ a, ∀ b, ∃ p∈cl a b, (p.1∈X x ↔ p.2=true))
    (neg : ∀ y, y.card=l+g → ¬f y → ∀ a, ¬∀ b, ∃ p∈cl a b, (p.1∈Y y ↔ p.2=true))
    (which : ∀ x y, x.card=l → y.card=l+g → (x\y).card=1 → ∀ a b p, p∈cl a b →
      (p.1∈X x ↔ p.2=true) → ¬(p.1∈Y y ↔ p.2=true) → p.1∈x ∧ p.1∉y) :
    ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool)
      (o : (Fin d → Bool) → Fin n), d ≤ Nat.clog 2 A + Nat.clog 2 B + Nat.clog 2 n ∧
      Local τ ∧ ∀ x y, x.card=l → y.card=l+g → f x → ¬f y → (x\y).card=1 →
       o (τ x y)∈x ∧ o (τ x y)∉y := by
  classical
  let G := fun (x y : Finset (Fin n)) => x.card=l ∧ y.card=l+g ∧ f x ∧ ¬f y ∧ (x\y).card=1
  let W := fun (x y : Finset (Fin n)) (i : Fin n) => i∈x ∧ i∉y
  let Ok := fun x a => ∀ b, ∃ p∈cl a b, (p.1∈X x ↔ p.2=true)
  let J := fun x => if h : ∃ a, Ok x a then h.choose.val else 0
  have ja {x y} (h : G x y) : ∃ a : Fin A, J x=a.val ∧ Ok x a := by
    have e : ∃ a, Ok x a := pos x h.1 h.2.2.1
    exact ⟨e.choose,dite_eq_left e,e.choose_spec⟩
  let L := fun y t => if h : ∃ b : Fin B, ∃ a : Fin A, a.val=t ∧
      ¬ ∃ p∈cl a b, (p.1∈Y y ↔ p.2=true) then h.choose.val else 0
  have lb {x y} (h : G x y) {a : Fin A} (av : J x=a.val) :
      ∃ b : Fin B, L y (J x)=b.val ∧ ¬∃ p∈cl a b,(p.1∈Y y ↔ p.2=true) := by
    obtain ⟨b,hb⟩ := Classical.not_forall.mp (neg y h.2.1 h.2.2.2.1 a)
    have ex : ∃ b : Fin B, ∃ a : Fin A, a.val=J x ∧ ¬ ∃ p∈cl a b,(p.1∈Y y ↔ p.2=true) :=
      ⟨b,a,av.symm,hb⟩
    obtain ⟨a',eq,v⟩ := ex.choose_spec
    have eqa : a'=a := Fin.ext (eq.trans av)
    exact ⟨ex.choose,dite_eq_left ex,eqa ▸ v⟩
  let d := (0+Nat.clog 2 n)+Nat.clog 2 B+Nat.clog 2 A
  have game : Game W d G := by
    apply numQuery _ (fun x _ => J x) (Or.inl (by intros; rfl))
    · intro x y h
      obtain ⟨a,eq,_⟩ := ja h
      exact eq ▸ a.isLt.trans_le (Nat.le_pow_clog (by decide) _)
    intro t
    apply numQuery _ (fun _ y => L y t) (Or.inr (by intros; rfl))
    · rintro x y ⟨h,ht⟩
      obtain ⟨a,eq,_⟩ := ja h
      obtain ⟨b,eb,_⟩ := lb h eq
      rw [←ht,eb]; exact b.isLt.trans_le (Nat.le_pow_clog (by decide) _)
    intro u
    let Hit := fun x (p : Fin n × Bool) => ∃ a : Fin A, ∃ b : Fin B, a.val=t ∧ b.val=u ∧ p∈cl a b ∧ (p.1∈X x ↔ p.2=true)
    let coord := fun x => if h : ∃ p, Hit x p then h.choose.1 else (⟨0,hn⟩ : Fin n)
    apply numQuery _ (fun x _ => (coord x).val) (Or.inl (by intros; rfl))
    · exact fun x _ _ => (coord x).isLt.trans_le (Nat.le_pow_clog (by decide) _)
    intro j
    refine ⟨if h : j<n then ⟨j,h⟩ else ⟨0,hn⟩,?_⟩
    rintro x y ⟨⟨⟨h,ht⟩,hu⟩,hj⟩
    obtain ⟨a,ea,ok⟩ := ja h
    obtain ⟨b,eb,bad⟩ := lb h ea
    have av : a.val=t := ea.symm.trans ht
    have bv : b.val=u := eb.symm.trans (by rw [ht]; exact hu)
    obtain ⟨p,pc,ps⟩ := ok b
    have ex : ∃ q, Hit x q := ⟨p,a,b,av,bv,pc,ps⟩
    obtain ⟨aa,bb,aa',bb',qc,qs⟩ := ex.choose_spec
    have eaa : aa=a := Fin.ext (aa'.trans av.symm)
    have ebb : bb=b := Fin.ext (bb'.trans bv.symm)
    subst aa; subst bb
    have win := which x y h.1 h.2.1 h.2.2.2.2 a b ex.choose qc qs (fun hy => bad ⟨_,qc,hy⟩)
    have cj : coord x=ex.choose.1 := by simp only [coord,dite_eq_left ex]
    have ji : j<n := hj ▸ (coord x).isLt
    have eq : (⟨j,ji⟩ : Fin n) = ex.choose.1 := (Fin.ext hj.symm).trans cj
    simpa only [dite_eq_left ji,eq,W] using win
  obtain ⟨τ,o,hl,hw⟩ := realize game
  exact ⟨d,τ,o,by dsimp [d]; omega,hl,fun x y a b c e h => hw x y ⟨a,b,c,e,h⟩⟩
end PEqualNP.Outside.L_clb_737

namespace PureCoordinates

def Edge {α : Type*} [DecidableEq α] (N : Finset α) (l g : ℕ) (f : Finset α → Prop) :=
  ∀ s t : Finset α, s ⊆ t → s \ N=t \ N → l≤s.card → t.card≤l+g → (f s ↔ f t)

theorem connected {α : Type*} [DecidableEq α] (N : Finset α) (l g : ℕ) (hg : 1≤g)
    (f : Finset α → Prop) (edge : Edge N l g f) (s t : Finset α)
    (base : s\N=t\N) (sl : l≤s.card) (su : s.card≤l+g)
    (tl : l≤t.card) (tu : t.card≤l+g) : f s ↔ f t := by
  classical
  let δ := fun s t : Finset α => (s\t).card+(t\s).card
  generalize hm : δ s t = d
  induction d using Nat.strong_induction_on generalizing s t with
  | ind d ih =>
    by_cases st : s⊆t
    · exact edge s t st base sl tu
    by_cases ts : t⊆s
    · exact (edge t s ts base.symm tl su).symm
    obtain ⟨a,as,at'⟩ := Finset.not_subset.mp st
    obtain ⟨b,bt,bs⟩ := Finset.not_subset.mp ts
    have aneg : a∈N := by
      by_contra ha
      have ai : a∈s\N := Finset.mem_sdiff.mpr ⟨as,ha⟩
      rw [base] at ai; exact at' (Finset.mem_sdiff.mp ai).1
    have bneg : b∈N := by
      by_contra hb
      have bi : b∈t\N := Finset.mem_sdiff.mpr ⟨bt,hb⟩
      rw [←base] at bi; exact bs (Finset.mem_sdiff.mp bi).1
    by_cases hh : l < s.card
    · let z := s.erase a
      have zs : z⊆s := Finset.erase_subset _ _
      have bz : z\N=s\N := by
        ext x
        simp only [z,Finset.mem_sdiff,Finset.mem_erase]
        by_cases h : x=a <;> simp_all
      have c := Finset.card_erase_of_mem as
      have zl : l≤z.card := by dsimp [z]; omega
      have zu : z.card≤l+g := (Finset.card_le_card zs).trans su
      have first : z\t = (s\t).erase a := by
        ext x; simp only [z,Finset.mem_sdiff,Finset.mem_erase]; tauto
      have snd : t\z = t\s := by
        ext x
        simp only [z,Finset.mem_sdiff,Finset.mem_erase]
        by_cases h : x=a <;> simp_all
      have dec : δ z t < d := by
        have ac := Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨as,at'⟩)
        have p := Finset.card_pos.mpr ⟨a, Finset.mem_sdiff.mpr ⟨as,at'⟩⟩
        dsimp [δ] at hm ⊢; rw [first,snd]; omega
      exact (edge z s zs bz zl su).symm.trans (ih _ dec z t (bz.trans base) zl zu tl tu rfl)
    · let z := insert b s
      have sz : s ⊆ z := Finset.subset_insert _ _
      have bz : z\N=s\N := by
        ext x; simp only [z,Finset.mem_sdiff,Finset.mem_insert]
        by_cases h : x=b <;> simp_all
      have c := Finset.card_insert_of_notMem bs
      have zl : l≤z.card := sl.trans (Finset.card_le_card sz)
      have zu : z.card≤l+g := by dsimp [z]; omega
      have first : z\t = s\t := by
        ext x; simp only [z,Finset.mem_sdiff,Finset.mem_insert]
        by_cases h : x=b <;> simp_all
      have snd : t\z = (t\s).erase b := by
        ext x; simp only [z,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]; tauto
      have dec : δ z t < d := by
        have ac := Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨bt,bs⟩)
        have p := Finset.card_pos.mpr ⟨b, Finset.mem_sdiff.mpr ⟨bt,bs⟩⟩
        dsimp [δ] at hm ⊢; rw [first,snd]; omega
      exact (edge s z sz bz.symm sl zu).trans (ih _ dec z t (bz.trans base) zl zu tl tu rfl)

theorem literalEdge (cl : Fin A → Fin B → Finset (Fin n × Bool)) (N : Finset (Fin n))
    (pure : ∀ a b p, p∈cl a b → p.1∈N → p.2=false)
    (f : Finset (Fin n) → Prop)
    (mono : ∀ s t : Finset (Fin n), s ⊆ t → l ≤ s.card → t.card ≤ l+g → f s → f t)
    (formula : ∀ S : Finset (Fin n), l≤S.card → S.card≤l+g →
      (f S ↔ ∃ a, ∀ b, ∃ p∈cl a b, (p.1∈S ↔ p.2=true))) : Edge N l g f := by
  intro s t st eq sl tu
  refine ⟨mono _ _ st sl tu,?_⟩
  intro ft
  obtain ⟨a,good⟩ := (formula _ (sl.trans (Finset.card_le_card st)) tu).mp ft
  apply (formula _ sl ((Finset.card_le_card st).trans tu)).mpr
  refine ⟨a,fun b => ?_⟩
  obtain ⟨⟨i,sign⟩,hc,ss⟩ := good b
  refine ⟨(i,sign),hc,?_⟩
  cases sign with
  | false => exact ⟨fun si => ss.mp (st si),fun h => Bool.noConfusion h⟩
  | true =>
    have ni : i∉N := fun h => Bool.noConfusion (pure a b (i,true) hc h)
    have tt : i∈t\N := Finset.mem_sdiff.mpr ⟨ss.mpr rfl,ni⟩
    rw [←eq] at tt
    exact ⟨fun _ => rfl,fun _ => (Finset.mem_sdiff.mp tt).1⟩

end PureCoordinates

namespace UnateBand
open Finset

theorem prefixFamily (N : Finset (Fin n)) :
    ∃ P : ℕ → Finset (Fin n), (∀ t,P t ⊆ N) ∧ (∀ t,(P t).card=min t N.card) ∧
      ∀ i j, min i N.card ≤ min j N.card → P i ⊆ P j := by
  classical
  let E : Fin N.card ≃ {i // i∈N} := by simpa using (Fintype.equivFin {i // i∈N}).symm
  let atN := fun (r : ℕ) (i : Fin (min r N.card)) =>
    (E (⟨i.val,i.isLt.trans_le (Nat.min_le_right _ _)⟩ : Fin N.card)).val
  let P := fun r => Finset.univ.image (atN r)
  refine ⟨P,?_,?_,?_⟩
  · intro r z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact (E _).property
  · intro r
    have inj : Function.Injective (atN r) := by
      intro i j h
      apply Fin.ext
      exact congrArg (fun z : Fin N.card => z.val) (E.injective (Subtype.ext h))
    rw [show P r = Finset.univ.image (atN r) from rfl, Finset.card_image_of_injective _ inj]
    simp
  · intro i j ij z hz
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨⟨k.val,k.isLt.trans_le ij⟩,Finset.mem_univ _,rfl⟩

theorem caps (N : Finset (Fin n)) (l g : ℕ) (hg : 1≤g) :
    ∃ X Y : Finset (Fin n) → Finset (Fin n),
    (∀ s, l≤s.card → s.card≤l+g → X s \ N = s \ N ∧ l≤(X s).card ∧ (X s).card≤l+g) ∧
    (∀ s, l≤s.card → s.card≤l+g → Y s \ N = s \ N ∧ l≤(Y s).card ∧ (Y s).card≤l+g) ∧
    ∀ x y, (x\y).card≤1 → ∀ i∈N, i∈Y y → i∈X x := by
  classical
  obtain ⟨P,sub,card,inc⟩ := prefixFamily N
  let combine := fun (s : Finset (Fin n)) (r : ℕ) => (s\N) ∪ P r
  have away (s : Finset (Fin n)) (r : ℕ) : combine s r \ N = s \ N := by
    ext i; simp only [combine,Finset.mem_sdiff,Finset.mem_union]
    constructor
    · rintro ⟨h,hN⟩
      rcases h with hh|hh
      · exact hh
      · exact False.elim (hN (sub r hh))
    · intro h; exact ⟨Or.inl h,h.2⟩
  have sz (s : Finset (Fin n)) (r : ℕ) : (combine s r).card=(s\N).card+min r N.card := by
    have dis : Disjoint (s\N) (P r) :=
      Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (sub r h2))
    exact (Finset.card_union_of_disjoint dis).trans (congrArg ((s\N).card+·) (card r))
  have bounds (s : Finset (Fin n)) : (s\N).card ≤ s.card ∧ s.card ≤ (s\N).card+N.card := by
    have h := Finset.card_sdiff_add_card_inter s N
    have hh : (s∩N).card ≤ N.card := Finset.card_le_card Finset.inter_subset_right
    omega
  let high := fun s : Finset (Fin n) => l+g-(s\N).card
  let low := fun s : Finset (Fin n) => l-(s\N).card
  refine ⟨fun s => combine s (high s),fun s => combine s (low s),?_,?_,?_⟩
  · intro s hl hu; refine ⟨away _ _,?_,?_⟩ <;> rw [sz] <;> dsimp [high] <;>
      have h := bounds s <;> omega
  · intro s hl hu; refine ⟨away _ _,?_,?_⟩ <;> rw [sz] <;> dsimp [low] <;>
      have h := bounds s <;> omega
  · intro x y hc i hi hiy
    have subd : (x\N)\(y\N) ⊆ x\y := by
      intro a ha
      obtain ⟨xm,ym⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨xx,nn⟩ := Finset.mem_sdiff.mp xm
      exact Finset.mem_sdiff.mpr ⟨xx,fun yy => ym (Finset.mem_sdiff.mpr ⟨yy,nn⟩)⟩
    have d0 := Finset.card_le_card subd
    have d1 := Finset.card_sdiff_add_card_inter (x\N) (y\N)
    have d2 : ((x\N)∩(y\N)).card ≤ (y\N).card := Finset.card_le_card Finset.inter_subset_right
    have cmp : min (low y) N.card ≤ min (high x) N.card := by
      dsimp [low,high]; omega
    rcases Finset.mem_union.mp hiy with out|pin
    · exact False.elim ((Finset.mem_sdiff.mp out).2 hi)
    · exact Finset.mem_union_right _ (inc _ _ cmp pin)

theorem physical (n l g A B : ℕ) (cl : Fin A → Fin B → Finset (Fin n × Bool))
    (f : Finset (Fin n) → Prop) (N : Finset (Fin n)) (hn : 1≤n) (hg : 1≤g)
    (signed : ∀ a b p, p∈cl a b → (p.1∈N ↔ p.2=false))
    (mono : ∀ s t : Finset (Fin n), s ⊆ t → l ≤ s.card → t.card ≤ l+g → f s → f t)
    (formula : ∀ S : Finset (Fin n), l≤S.card → S.card≤l+g →
      (f S ↔ ∃ a, ∀ b, ∃ p∈cl a b, (p.1∈S ↔ p.2=true))) :
    ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool)
      (o : (Fin d → Bool) → Fin n), d ≤ Nat.clog 2 A + Nat.clog 2 B + Nat.clog 2 n ∧
      (∀ t : Fin d, ∀ w : Fin d → Bool,
        (∀ x y y' : Finset (Fin n), (∀u<t,τ x y u=w u) → (∀u<t,τ x y' u=w u) → τ x y t=τ x y' t) ∨
        (∀ x x' y : Finset (Fin n), (∀u<t,τ x y u=w u) → (∀u<t,τ x' y u=w u) → τ x y t=τ x' y t)) ∧
      ∀ x y : Finset (Fin n), x.card=l → y.card=l+g → f x → ¬f y → (x\y).card=1 →
        o (τ x y)∈x ∧ o (τ x y)∉y := by
  classical
  obtain ⟨X,Y,hx,hy,order⟩ := caps N l g hg
  have edge := PureCoordinates.literalEdge cl N (fun a b p hp => (signed a b p hp).mp) f mono formula
  apply PEqualNP.Outside.L_clb_737.selectedLiterals n l g A B cl f X Y hn
  · intro x xc fx
    obtain ⟨base,lo,hi⟩ := hx x (by omega) (by omega)
    exact (formula _ lo hi).mp ((PureCoordinates.connected N l g hg f edge _ _ base lo hi xc.ge (by omega)).mpr fx)
  · intro y yc fy a good
    obtain ⟨base,lo,hi⟩ := hy y (by omega) yc.le
    exact fy ((PureCoordinates.connected N l g hg f edge _ _ base lo hi (by omega) yc.le).mp
      ((formula _ lo hi).mpr ⟨a,good⟩))
  · intro x y xc yc d a b p hp px py
    obtain ⟨i,s⟩ := p
    cases s with
    | false =>
      have ni := (signed a b (i,false) hp).mpr rfl
      have iy : i∈Y y := by
        by_contra h; exact py (by simp [h])
      exact False.elim (Bool.noConfusion (px.mp (order x y d.le i ni iy)))
    | true =>
      have ni : i∉N := fun h => Bool.noConfusion ((signed a b (i,true) hp).mp h)
      have xx : i∈X x \ N := Finset.mem_sdiff.mpr ⟨px.mpr rfl,ni⟩
      rw [(hx x (by omega) (by omega)).1] at xx
      refine ⟨(Finset.mem_sdiff.mp xx).1,?_⟩
      intro yy
      have hh : i∈y\N := Finset.mem_sdiff.mpr ⟨yy,ni⟩
      rw [←(hy y (by omega) yc.le).1] at hh
      exact py ⟨fun _ => rfl,fun _ => (Finset.mem_sdiff.mp hh).1⟩
end UnateBand
