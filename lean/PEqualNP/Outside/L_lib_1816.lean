import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1816

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Pair (V : Type) := Finset V × Finset V

def Ideal (R : V → V → Prop) (I : Finset V) :=
  ∀ i j, R i j → j ∈ I → i ∈ I

def Adj (R : V → V → Prop) (i j : V) := R i j ∨ R j i

def Diff (p : Pair V) (x : V) := ¬ (x ∈ p.1 ↔ x ∈ p.2)

inductive Walk (R : V → V → Prop) (d : V → Prop) (b : V) : V → Prop
  | start : d b → Walk R d b b
  | step {x y} : Walk R d b x → Adj R x y → d y → Walk R d b y

abbrev W (R : V → V → Prop) (b : V) (p : Pair V) := Walk R (Diff p) b

lemma inside {R : V → V → Prop} {d b x} (h : Walk R d b x) : d x := by
  cases h <;> assumption

noncomputable def flip (R : V → V → Prop) (b : V) (p : Pair V) : Pair V := by
  classical
  exact (Finset.univ.filter (fun x => if W R b p x then x ∈ p.2 else x ∈ p.1),
    Finset.univ.filter (fun x => if W R b p x then x ∈ p.1 else x ∈ p.2))

section
variable (R : V → V → Prop) (b : V) (p : Pair V)

lemma first (x : V) : x ∈ (flip R b p).1 ↔
    (W R b p x ∧ x ∈ p.2) ∨ (¬ W R b p x ∧ x ∈ p.1) := by
  classical
  by_cases h : W R b p x <;> simp [flip,h]

lemma second (x : V) : x ∈ (flip R b p).2 ↔
    (W R b p x ∧ x ∈ p.1) ∨ (¬ W R b p x ∧ x ∈ p.2) := by
  classical
  by_cases h : W R b p x <;> simp [flip,h]

lemma diff_flip : Diff (flip R b p) = Diff p := by
  funext x
  apply propext
  simp only [Diff,first,second]
  tauto

lemma twice : flip R b (flip R b p) = p := by
  apply Prod.ext <;> ext x <;>
    simp only [first, second, W, diff_flip] <;> tauto

lemma at_base : (b ∈ (flip R b p).1 ↔ b ∈ p.2) ∧
    (b ∈ (flip R b p).2 ↔ b ∈ p.1) := by
  have h : Diff p b → W R b p b := Walk.start
  simp only [Diff] at h
  simp only [first,second]
  tauto

lemma side (h₁ : Ideal R p.1) (h₂ : Ideal R p.2) {x : V} (h : W R b p x) :
    (x ∈ p.1 ↔ b ∈ p.1) ∧ (x ∈ p.2 ↔ b ∈ p.2) := by
  induction h with
  | start => exact ⟨Iff.rfl,Iff.rfl⟩
  | @step x y hx e dy ih =>
    have dx := inside hx
    unfold Diff at dx dy
    rcases e with e|e
    · specialize h₁ x y e
      specialize h₂ x y e
      tauto
    · specialize h₁ y x e
      specialize h₂ y x e
      tauto

lemma valid (h₁ : Ideal R p.1) (h₂ : Ideal R p.2) :
    Ideal R (flip R b p).1 ∧ Ideal R (flip R b p).2 := by
  constructor <;> intro i j e <;> simp only [first,second] <;>
    have f : W R b p i → Diff p j → W R b p j := fun h => Walk.step h (Or.inl e) <;>
    have g : W R b p j → Diff p i → W R b p i := fun h => Walk.step h (Or.inr e) <;>
    unfold Diff at f g <;> specialize h₁ i j e <;> specialize h₂ i j e <;> tauto

lemma pins {S X : Finset V} (h₁ : p.1 ∩ S = X) (h₂ : p.2 ∩ S = X) :
    (flip R b p).1 ∩ S = X ∧ (flip R b p).2 ∩ S = X := by
  constructor <;> ext x <;>
    have h := Finset.ext_iff.mp h₁ x <;> have k := Finset.ext_iff.mp h₂ x <;>
    simp only [Finset.mem_inter, first, second] at * <;> tauto

end

def Conv (R : V → V → Prop) (U : Finset V) :=
  ∀ i ∈ U, ∀ j ∈ U, ∀ k, R i k → R k j → k ∈ U

def Conn (R : V → V → Prop) (U : Finset V) :=
  ∀ D : Finset V, D ⊆ U → D.Nonempty → D ≠ U →
    ∃ i ∈ D, ∃ j ∈ U \ D, Adj R i j

lemma spans {R : V → V → Prop} {U : Finset V} (hc : Conn R U)
    {b : V} (hb : b ∈ U) {d : V → Prop} (hd : ∀ x ∈ U, d x) :
    ∀ x ∈ U, Walk R d b x := by
  classical
  let D := U.filter (Walk R d b)
  have sub : D ⊆ U := Finset.filter_subset _ _
  have base : b ∈ D := Finset.mem_filter.mpr ⟨hb, Walk.start (hd b hb)⟩
  have eq : D = U := by
    by_contra ne
    obtain ⟨i,hi,j,hj,e⟩ := hc D sub ⟨b,base⟩ ne
    obtain ⟨ju,jn⟩ := Finset.mem_sdiff.mp hj
    exact jn (Finset.mem_filter.mpr ⟨ju,Walk.step (Finset.mem_filter.mp hi).2 e (hd j ju)⟩)
  intro x hx
  exact (Finset.mem_filter.mp (eq.symm ▸ hx : x ∈ D)).2

lemma component {R : V → V → Prop} {b : V} {p : Pair V}
    (h₁ : Ideal R p.1) (h₂ : Ideal R p.2) {a : V} (ha : W R b p a)
    {S X : Finset V} (p₁ : p.1 ∩ S = X) (p₂ : p.2 ∩ S = X) :
    ∃ U : Finset V, a ∈ U ∧ b ∈ U ∧ Conv R U ∧ Conn R U ∧ Disjoint U S := by
  classical
  let U := Finset.univ.filter (W R b p)
  have mem (x : V) : x ∈ U ↔ W R b p x := by simp [U]
  obtain ⟨s,t⟩ := side R b p h₁ h₂ ha
  have ad := inside ha
  have bd : Diff p b := by unfold Diff at *; tauto
  refine ⟨U,(mem a).2 ha,(mem b).2 (Walk.start bd),?_,?_,?_⟩
  · intro i hi j hj k e f
    have wi := (mem i).1 hi
    have wj := (mem j).1 hj
    have si := side R b p h₁ h₂ wi
    have sj := side R b p h₁ h₂ wj
    apply (mem k).2
    apply Walk.step wi (Or.inl e)
    intro eq
    apply bd
    exact ⟨fun h => si.2.mp (h₂ i k e (eq.mp (h₁ k j f (sj.1.mpr h)))),
      fun h => si.1.mp (h₁ i k e (eq.mpr (h₂ k j f (sj.2.mpr h))))⟩
  · intro D sub hn ne
    by_contra no
    have same {i j : V} (wi : W R b p i) (wj : W R b p j) (e : Adj R i j) :
        i ∈ D ↔ j ∈ D := by
      constructor
      · intro hi
        by_contra hj
        exact no ⟨i,hi,j,Finset.mem_sdiff.mpr ⟨(mem j).2 wj,hj⟩,e⟩
      · intro hj
        by_contra hi
        exact no ⟨j,hj,i,Finset.mem_sdiff.mpr ⟨(mem i).2 wi,hi⟩,e.elim Or.inr Or.inl⟩
    have allsame {x : V} (w : W R b p x) : b ∈ D ↔ x ∈ D := by
      induction w with
      | start => rfl
      | step h e d ih => exact ih.trans (same h (Walk.step h e d) e)
    obtain ⟨x,hx⟩ := hn
    have base := (allsame ((mem x).1 (sub hx))).2 hx
    exact ne (Finset.Subset.antisymm sub (fun y hy => (allsame ((mem y).1 hy)).1 base))
  · apply Finset.disjoint_left.mpr
    intro x hx hs
    have d := inside ((mem x).1 hx)
    have h := Finset.ext_iff.mp p₁ x
    have k := Finset.ext_iff.mp p₂ x
    simp only [Finset.mem_inter,hs,and_true] at h k
    exact d (h.trans k.symm)

lemma counts {R : V → V → Prop} {a b : V} {S X : Finset V} (F : Finset (Finset V))
    (hf : ∀ I, I ∈ F ↔ Ideal R I ∧ I ∩ S = X) :
    let c := fun (A : Finset V) => (F.filter fun I => A ⊆ I).card
    c {a} * c {b} ≤ F.card * c {a,b} ∧
    (c {a} * c {b} < F.card * c {a,b} ↔
      ∃ p : Pair V, p.1 ∈ F ∧ p.2 ∈ F ∧ a ∈ p.1 ∧ b ∈ p.1 ∧ W R b p a) := by
  classical
  dsimp only
  let D := (F.filter (fun I => ({a} : Finset V) ⊆ I)) ×ˢ
    (F.filter (fun I => ({b} : Finset V) ⊆ I))
  let T := (F.filter (fun I => ({a,b} : Finset V) ⊆ I)) ×ˢ F
  have dm (p : Pair V) : p ∈ D ↔ (p.1 ∈ F ∧ a ∈ p.1) ∧ (p.2 ∈ F ∧ b ∈ p.2) := by
    simp [D]
  have tm (p : Pair V) : p ∈ T ↔ (p.1 ∈ F ∧ a ∈ p.1 ∧ b ∈ p.1) ∧ p.2 ∈ F := by
    simp [T,Finset.insert_subset_iff]
  have fc (p : Pair V) (h₁ : p.1 ∈ F) (h₂ : p.2 ∈ F) :
      (flip R b p).1 ∈ F ∧ (flip R b p).2 ∈ F := by
    obtain ⟨i,h⟩ := (hf _).1 h₁
    obtain ⟨j,k⟩ := (hf _).1 h₂
    have v := valid R b p i j
    have u := pins R b p h k
    exact ⟨(hf _).2 ⟨v.1,u.1⟩,(hf _).2 ⟨v.2,u.2⟩⟩
  let E := D.image (flip R b)
  have em (p : Pair V) : p ∈ E ↔ flip R b p ∈ D := by
    constructor
    · rintro h
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      simpa only [twice] using hq
    · intro h
      exact Finset.mem_image.mpr ⟨_,h,twice R b p⟩
  have sub : E ⊆ T := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨⟨hu,ha⟩,hv,hb⟩ := (dm p).1 hp
    have f := fc p hu hv
    have nw : ¬ W R b p a := by
      intro w
      have s := side R b p ((hf _).1 hu).1 ((hf _).1 hv).1 w
      exact inside w (iff_of_true ha (s.2.mpr hb))
    exact (tm _).2 ⟨⟨f.1,(first R b p a).2 (Or.inr ⟨nw,ha⟩),(at_base R b p).1.mpr hb⟩,f.2⟩
  have ce : E.card = D.card := Finset.card_image_of_injective _ (Function.LeftInverse.injective
    (twice R b))
  have ct : T.card = F.card * (F.filter (fun I => ({a,b} : Finset V) ⊆ I)).card := by
    rw [Finset.card_product,Nat.mul_comm]
  rw [← Finset.card_product, ← ct]
  change D.card ≤ T.card ∧ (D.card < T.card ↔ _)
  rw [← ce]
  refine ⟨Finset.card_le_card sub,?_,?_⟩
  · intro h
    obtain ⟨p,hp,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card h
    obtain ⟨⟨hu,ha,hb⟩,hv⟩ := (tm p).1 hp
    refine ⟨p,hu,hv,ha,hb,?_⟩
    by_contra nw
    have f := fc p hu hv
    exact hn ((em p).2 ((dm _).2 ⟨⟨f.1,(first R b p a).2 (Or.inr ⟨nw,ha⟩)⟩,
      f.2,(at_base R b p).2.mpr hb⟩))
  · rintro ⟨p,hu,hv,ha,hb,w⟩
    apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
    intro eq
    have hp := (tm p).2 ⟨⟨hu,ha,hb⟩,hv⟩
    rw [← eq] at hp
    have hh := (first R b p a).1 ((dm _).1 ((em p).1 hp)).1.2
    rcases hh with h|h
    · exact inside w (iff_of_true ha h.2)
    · exact h.1 w

def Leq (R : V → V → Prop) (i j : V) := i = j ∨ R i j

lemma chain {R : V → V → Prop} (tr : ∀ i j k, R i j → R j k → R i k)
    {i j k : V} (h : Leq R i j) (f : Leq R j k) : Leq R i k := by
  rcases h with rfl|e
  · exact f
  rcases f with rfl|g
  · exact Or.inr e
  · exact Or.inr (tr _ _ _ e g)

lemma middle {R : V → V → Prop} {U : Finset V} (cv : Conv R U)
    {i k j : V} (hi : i ∈ U) (hj : j ∈ U) (e : Leq R i k) (f : Leq R k j) : k ∈ U := by
  rcases e with rfl|e
  · exact hi
  rcases f with rfl|f
  · exact hj
  · exact cv i hi j hj k e f

lemma realize {R : V → V → Prop} (tr : ∀ i j k, R i j → R j k → R i k)
    {a b : V} {U S : Finset V} (ha : a ∈ U) (hb : b ∈ U) (cv : Conv R U)
    (cn : Conn R U) (ds : Disjoint U S) :
    ∃ p : Pair V, Ideal R p.1 ∧ Ideal R p.2 ∧ p.1 ∩ S = p.2 ∩ S ∧
      a ∈ p.1 ∧ b ∈ p.1 ∧ W R b p a := by
  classical
  let I := Finset.univ.filter fun i => ∃ j ∈ U, Leq R i j
  have m (i : V) : i ∈ I ↔ ∃ j ∈ U, Leq R i j := by simp [I]
  have sub : U ⊆ I := fun i hi => (m i).2 ⟨i,hi,Or.inl rfl⟩
  have ideal : Ideal R I := by
    intro i j e hj
    obtain ⟨k,hk,f⟩ := (m j).1 hj
    exact (m i).2 ⟨k,hk,chain tr (Or.inr e) f⟩
  refine ⟨(I,I \ U),ideal,?_,?_,sub ha,sub hb,?_⟩
  · intro i j e hj
    obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨k,hk,f⟩ := (m j).1 h
    exact Finset.mem_sdiff.mpr ⟨ideal i j e h, fun hi => hn (middle cv hi hk (Or.inr e) f)⟩
  · ext x
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    have h : x ∈ U → x ∈ S → False := fun hu => Finset.disjoint_left.mp ds hu
    tauto
  · apply spans cn hb _ a ha
    intro x hx h
    exact (Finset.mem_sdiff.mp (h.mp (sub hx))).2 hx

lemma interval {R : V → V → Prop} (tr : ∀ i j k, R i j → R j k → R i k)
    {a b : V} (e : R a b) (S : Finset V) :
    (¬ ∃ U : Finset V, a ∈ U ∧ b ∈ U ∧ Conv R U ∧ Conn R U ∧ Disjoint U S) ↔
      ∃ v ∈ S, Leq R a v ∧ Leq R v b := by
  classical
  constructor
  · intro no
    by_contra miss
    let U := Finset.univ.filter fun x => Leq R a x ∧ Leq R x b
    have m (x : V) : x ∈ U ↔ Leq R a x ∧ Leq R x b := by simp [U]
    have ha := (m a).2 ⟨Or.inl rfl,Or.inr e⟩
    apply no
    refine ⟨U,ha,(m b).2 ⟨Or.inr e,Or.inl rfl⟩,?_,?_,?_⟩
    · intro i hi j hj k f g
      exact (m k).2 ⟨chain tr ((m i).1 hi).1 (Or.inr f),chain tr (Or.inr g) ((m j).1 hj).2⟩
    · intro D sub hn ne
      by_cases hd : a ∈ D
      · obtain ⟨j,hj,notj⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
        refine ⟨a,hd,j,Finset.mem_sdiff.mpr ⟨hj,notj⟩,Or.inl ?_⟩
        exact ((m j).1 hj).1.resolve_left (fun h => notj (h ▸ hd))
      · obtain ⟨i,hi⟩ := hn
        refine ⟨i,hi,a,Finset.mem_sdiff.mpr ⟨ha,hd⟩,Or.inr ?_⟩
        exact ((m i).1 (sub hi)).1.resolve_left (fun h => hd (h ▸ hi))
    · exact Finset.disjoint_left.mpr (fun {x} hx hs => miss ⟨x,hs,(m x).1 hx⟩)
  · rintro ⟨v,hs,e,f⟩ ⟨U,ha,hb,cv,_,ds⟩
    exact Finset.disjoint_left.mp ds (middle cv ha hb e f) hs

end PEqualNP.Outside.L_lib_1816

open PEqualNP.Outside.L_lib_1816

theorem PEqualNP.Outside.L_lib_1816 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (R : Fin n → Fin n → Prop), (∀ i, ¬ R i i) →
(∀ i j k, R i j → R j k → R i k) →
let V := Fin n
let Mask := Finset V
let ideals := Finset.univ.filter (fun X : Mask => ∀ i j : V, R i j → j ∈ X → i ∈ X)
let convex := fun (U : Mask) => ∀ i ∈ U, ∀ j ∈ U, ∀ k : V, R i k → R k j → k ∈ U
let connected := fun (U : Mask) => ∀ D : Mask, D ⊆ U → D.Nonempty → D ≠ U →
  ∃ i ∈ D, ∃ j ∈ U \ D, R i j ∨ R j i
∀ (a b : V) (S : Mask), a ≠ b →
let cells := fun (X : Mask) => ideals.filter (fun I => I ∩ S = X)
let cnt := fun (X A : Mask) => ((cells X).filter (fun I => A ⊆ I)).card
let dep := fun (X : Mask) => (cells X).card * cnt X {a,b} > cnt X {a} * cnt X {b}
(∀ X : Mask, cnt X {a} * cnt X {b} ≤ (cells X).card * cnt X {a,b}) ∧
((∃ X : Mask, (cells X).Nonempty ∧ dep X) ↔
  ∃ U : Mask, a ∈ U ∧ b ∈ U ∧ convex U ∧ connected U ∧ Disjoint U S) ∧
((R a b) →
  ((∀ X : Mask, ¬ dep X) ↔
    ∃ v ∈ S, (v = a ∨ R a v) ∧ (v = b ∨ R v b)))) := by
  intro n R _ tr V Mask ideals convex connected a b S _ cells cnt dep
  classical
  letI : DecidableEq V := fun _ _ => Classical.propDecidable _
  have hf (X : Mask) (I : Mask) : I ∈ cells X ↔ L_lib_1816.Ideal R I ∧ I ∩ S = X := by
    simp [cells,ideals,L_lib_1816.Ideal]
    intro _
    rfl
  have cnt_eq (X A : Mask) : cnt X A = ((cells X).filter (fun I => A ⊆ I)).card := by
    apply congrArg Finset.card
    ext I
    simp [cnt]
  have c (X : Mask) : cnt X {a} * cnt X {b} ≤ (cells X).card * cnt X {a,b} ∧
      (dep X ↔ ∃ p : Pair V, p.1 ∈ cells X ∧ p.2 ∈ cells X ∧ a ∈ p.1 ∧ b ∈ p.1 ∧ W R b p a) := by
    simp only [dep,cnt_eq]
    exact counts (V := V) (a := a) (b := b) (cells X) (hf X)
  have equiv : (∃ X : Mask, (cells X).Nonempty ∧ dep X) ↔
      ∃ U : Mask, a ∈ U ∧ b ∈ U ∧ convex U ∧ connected U ∧ Disjoint U S := by
    constructor
    · rintro ⟨X,_,h⟩
      obtain ⟨p,h₁,h₂,_,_,w⟩ := (c X).2.mp h
      obtain ⟨u,t⟩ := (hf X _).1 h₁
      obtain ⟨v,s⟩ := (hf X _).1 h₂
      exact component u v w t s
    · rintro ⟨U,ha,hb,cv,cn,ds⟩
      obtain ⟨p,u,v,eq,ha',hb',w⟩ := realize tr ha hb cv cn ds
      let X := p.1 ∩ S
      have h₁ : p.1 ∈ cells X := (hf X _).2 ⟨u,rfl⟩
      have h₂ : p.2 ∈ cells X := (hf X _).2 ⟨v,eq.symm⟩
      exact ⟨X,⟨_,h₁⟩,(c X).2.mpr ⟨p,h₁,h₂,ha',hb',w⟩⟩
  refine ⟨fun X => (c X).1,equiv,?_⟩
  intro rab
  have nonempty {X} (h : dep X) : (cells X).Nonempty := by
    obtain ⟨p,h₁,_⟩ := (c X).2.mp h
    exact ⟨_,h₁⟩
  have neg : (∀ X, ¬ dep X) ↔ ¬ ∃ X, (cells X).Nonempty ∧ dep X := by
    constructor
    · rintro h ⟨X,_,d⟩
      exact h X d
    · intro h X d
      exact h ⟨X,nonempty d,d⟩
  rw [neg, equiv]
  simpa only [convex,connected,Conv,Conn,Adj,Leq,eq_comm,V] using interval (V := V) tr rab S
