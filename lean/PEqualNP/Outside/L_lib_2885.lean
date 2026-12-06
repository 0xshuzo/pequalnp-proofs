import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2885

abbrev C := Fin 3
def M (s a b c : C) := if a = b ∨ a = c then a else if b = c then b else s
def D (a b c : C) := M a a b c

lemma selectM : ∀ s a b c : C, M s a b c = a ∨ M s a b c = b ∨ M s a b c = c := by
  decide +kernel

lemma selectD (a b c : C) : D a b c = a ∨ D a b c = b ∨ D a b c = c := selectM a a b c

def two (A B E : Prop) := (A ∧ B) ∨ (A ∧ E) ∨ (B ∧ E)

lemma intersect {A B E F G H : Prop} (h : two A B E) (k : two F G H) :
    (A ∧ F) ∨ (B ∧ G) ∨ (E ∧ H) := by
  unfold two at *; tauto

def cut (s a x z : C) := M s a x z = a

lemma cutTwo : ∀ s a x z v w : C, a ≠ x → cut s a x (M s z v w) →
    two (cut s a x z) (cut s a x v) (cut s a x w) := by
  unfold cut two
  decide +kernel

lemma misc : (∀ s a x : C, cut s a x a) ∧
    (∀ s a b c : C, M s a b c = M s b a c) ∧
    (∀ a b : C, D a a b = a ∧ D a b a = a ∧ D b a a = a) := by
  unfold cut; decide +kernel

def hull (s t : C) (R : C → C → Prop) (a b : C) :=
  (∃ y, R a y) ∧ (∃ x, R x b) ∧
  ∀ p q u v, p ≠ q → u ≠ v → cut s p q a → cut t u v b →
    ∃ x y, R x y ∧ cut s p q x ∧ cut t u v y

lemma injectHull {s t a b : C} {R : C → C → Prop} (h : R a b) : hull s t R a b :=
  ⟨⟨_,h⟩, ⟨_,h⟩, fun _ _ _ _ _ _ hp hq => ⟨_,_,h,hp,hq⟩⟩

lemma genHull {s t a b : C} {R : C → C → Prop} (h : hull s t R a b) :
    ∃ d e f x y z, R d x ∧ R e y ∧ R f z ∧ M s d e f = a ∧ M t x y z = b := by
  obtain ⟨⟨y,hy⟩,⟨x,hx⟩,hc⟩ := h
  by_cases hr : R a b
  · exact ⟨a,a,a,b,b,b,hr,hr,hr,by simp [M],by simp [M]⟩
  have hax : a ≠ x := fun e => hr (e ▸ hx)
  have hby : b ≠ y := fun e => hr (e ▸ hy)
  obtain ⟨z,w,hzw,hz,hw⟩ := hc a x b y hax hby (misc.1 ..) (misc.1 ..)
  exact ⟨a,x,z,y,b,w,hy,hx,hzw,hz,(misc.2.1 ..).trans hw⟩

lemma hullClosed {s t a b c x y z : C} {R : C → C → Prop}
    (A : hull s t R a x) (B : hull s t R b y) (E : hull s t R c z) :
    hull s t R (M s a b c) (M t x y z) := by
  refine ⟨?_,?_,?_⟩
  · rcases selectM s a b c with h|h|h <;> rw [h]
    exacts [A.1,B.1,E.1]
  · rcases selectM t x y z with h|h|h <;> rw [h]
    exacts [A.2.1,B.2.1,E.2.1]
  · intro p q u v ne nv hp hu
    rcases intersect (cutTwo _ _ _ _ _ _ ne hp) (cutTwo _ _ _ _ _ _ nv hu) with h|h|h
    exacts [A.2.2 _ _ _ _ ne nv h.1 h.2, B.2.2 _ _ _ _ ne nv h.1 h.2,
      E.2.2 _ _ _ _ ne nv h.1 h.2]

abbrev Tab (I : Type) := I → I → C → C → Prop
def S {I} (R : Tab I) : Tab I := fun i j a b =>
  R i j a b ∧ ∀ k, ∃ u, R i k a u ∧ R k j u b
def U {I} (R : Tab I) : Nat → Tab I :=
  Nat.rec (motive := fun _ => Tab I) R (fun _ V => S V)
def SymmT {I} (R : Tab I) := ∀ i j a b, R i j a b → R j i b a
def Diag {I} (R : Tab I) := ∀ i a b, R i i a b → a = b
def Closed {I} (R : Tab I) := ∀ i j a b c x y z,
  R i j a x → R i j b y → R i j c z → R i j (D a b c) (D x y z)

lemma down {I} {R : Tab I} {k l : Nat} (h : k ≤ l) {i j a b}
    (hr : U R l i j a b) : U R k i j a b := by
  induction h with
  | refl => exact hr
  | step _ ih => exact ih hr.1

lemma symU {I} {R : Tab I} (h : SymmT R) (k : Nat) : SymmT (U R k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro i j a b hr
    refine ⟨ih _ _ _ _ hr.1, fun p => ?_⟩
    obtain ⟨u,ha,hb⟩ := hr.2 p
    exact ⟨u,ih _ _ _ _ hb,ih _ _ _ _ ha⟩

lemma closedU {I} {R : Tab I} (h : Closed R) (k : Nat) : Closed (U R k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro i j a b c x y z A B E
    refine ⟨ih _ _ _ _ _ _ _ _ A.1 B.1 E.1, fun p => ?_⟩
    obtain ⟨u,ha,ka⟩ := A.2 p
    obtain ⟨v,hb,kb⟩ := B.2 p
    obtain ⟨w,hc,kc⟩ := E.2 p
    exact ⟨D u v w,ih _ _ _ _ _ _ _ _ ha hb hc,ih _ _ _ _ _ _ _ _ ka kb kc⟩

lemma extendAt {I} {R : Tab I} (cl : Closed R) (di : Diag R) (sy : SymmT R)
    (k : Nat) (j : I) (V : I → Prop) (f : I → C) (v₀ : ∃ i, V i)
    (h : ∀ i, V i → ∀ l, V l → U R (k+2) i l (f i) (f l)) :
    ∃ u, U R k j j u u ∧ ∀ i, V i → U R k i j (f i) u := by
  classical
  let G := fun u => U R k j j u u ∧ ∀ l, ∃ w, U R k l j w u
  have pair (i l) (hi : V i) (hl : V l) :
      ∃ u, G u ∧ U R k i j (f i) u ∧ U R k l j (f l) u := by
    obtain ⟨u,A,B⟩ := (h i hi l hl).2 j
    obtain ⟨v,_,hv⟩ := A.2 j
    have eq := di j v u (down (Nat.zero_le k) hv)
    subst v
    refine ⟨u,⟨hv,fun l => ?_⟩,A.1,?_⟩
    · obtain ⟨w,_,hw⟩ := A.2 l
      exact ⟨w,hw⟩
    · exact symU sy k _ _ _ _ B.1
  by_contra! hn
  obtain ⟨i₀,hi₀⟩ := v₀
  have bad (u : C) : ∃ i, V i ∧ (G u → ¬ U R k i j (f i) u) := by
    by_cases g : G u
    · obtain ⟨i,hi,hn'⟩ := hn u g.1
      exact ⟨i,hi,fun _ => hn'⟩
    · exact ⟨i₀,hi₀,fun h => (g h).elim⟩
  choose idx vi no using bad
  obtain ⟨a,ga,a0,a1⟩ := pair (idx 0) (idx 1) (vi 0) (vi 1)
  obtain ⟨b,gb,b0,b2⟩ := pair (idx 0) (idx 2) (vi 0) (vi 2)
  obtain ⟨c,gc,c1,c2⟩ := pair (idx 1) (idx 2) (vi 1) (vi 2)
  let d := D a b c
  have gd : G d := by
    rcases selectD a b c with e|e|e <;> unfold d <;> rw [e]
    exacts [ga,gb,gc]
  obtain ⟨w0,h0⟩ := gc.2 (idx 0)
  obtain ⟨w1,h1⟩ := gb.2 (idx 1)
  obtain ⟨w2,h2⟩ := ga.2 (idx 2)
  have H0 := closedU cl k _ _ _ _ _ _ _ _ a0 b0 h0
  have H1 := closedU cl k _ _ _ _ _ _ _ _ a1 h1 c1
  have H2 := closedU cl k _ _ _ _ _ _ _ _ h2 b2 c2
  rw [(misc.2.2 ..).1] at H0
  rw [(misc.2.2 ..).2.1] at H1
  rw [(misc.2.2 ..).2.2] at H2
  have exhaust : ∀ d : C, d = 0 ∨ d = 1 ∨ d = 2 := by decide
  rcases exhaust d with e|e|e
  · apply no d gd; rw [e]; simpa only [e] using (show U R k (idx 0) j (f (idx 0)) d from H0)
  · apply no d gd; rw [e]; simpa only [e] using (show U R k (idx 1) j (f (idx 1)) d from H1)
  · apply no d gd; rw [e]; simpa only [e] using (show U R k (idx 2) j (f (idx 2)) d from H2)

lemma solve {n : Nat} {R : Tab (Fin (n+1))} (cl : Closed R) (di : Diag R) (sy : SymmT R)
    {s : C} (hs : U R (9*(n+1)^2) 0 0 s s) : ∃ f : Fin (n+1) → C, ∀ i j, R i j (f i) (f j) := by
  have build (p : Nat) (hp : p ≤ n) : ∃ f : Fin (n+1) → C, ∀ i : Fin (n+1), i.val ≤ p →
      ∀ l : Fin (n+1), l.val ≤ p → U R (2*(n-p)) i l (f i) (f l) := by
    induction p with
    | zero =>
      refine ⟨fun _ => s, fun i hi l hl => ?_⟩
      have ei : i = 0 := Fin.ext (by simpa using hi)
      have el : l = 0 := Fin.ext (by simpa using hl)
      subst i l
      exact down (by simp only [Nat.sub_zero]; nlinarith [Nat.zero_le (n*n)]) hs
    | succ p ih =>
      obtain ⟨f,hf⟩ := ih (by omega)
      let j : Fin (n+1) := ⟨p+1,by omega⟩
      let k := 2*(n-(p+1))
      have e : k+2 = 2*(n-p) := by dsimp [k]; omega
      obtain ⟨u,hu,leg⟩ := extendAt cl di sy k j (fun i => i.val ≤ p) f
        ⟨0,Nat.zero_le _⟩ (by rwa [e])
      refine ⟨fun i => if i = j then u else f i, fun i hi l hl => ?_⟩
      have old (a : Fin (n+1)) (ha : a.val ≤ p+1) (ne : a ≠ j) : a.val ≤ p := by
        have hne : a.val ≠ p+1 := fun h => ne (Fin.ext h)
        omega
      change U R k i l (if i = j then u else f i) (if l = j then u else f l)
      split_ifs with a b b
      · subst i l; exact hu
      · subst i; exact symU sy k _ _ _ _ (leg l (old l hl b))
      · subst l; exact leg i (old i hi a)
      · exact down (by dsimp [k] at e; omega) (hf i (old i hi a) l (old l hl b))
  obtain ⟨f,hf⟩ := build n le_rfl
  exact ⟨f,fun i j => down (Nat.zero_le _) (hf i (by omega) j (by omega))⟩

def Accept (R : C → C → Prop) (A B : C → Prop) (s t : C) :=
  ∀ a b c x y z, R a x → R b y → R c z →
    R (M s a b c) (M t x y z) ∨ A (M s a b c) ∨ B (M t x y z)

lemma mode (a b c : C) : (∀ s, M s a b c = s) ∨ ∃ v, ∀ s, M s a b c = v := by
  by_cases h : a = b ∨ a = c
  · exact Or.inr ⟨a,fun _ => by simp [M,h]⟩
  by_cases k : b = c
  · exact Or.inr ⟨b,fun _ => by simp [M,k]⟩
  · exact Or.inl (fun _ => by simp [M,h,k])

lemma upgrade {R A B s t s' t'} (h : Accept R A B s t)
    (hs : s' = s ∨ A s') (ht : t' = t ∨ B t') : Accept R A B s' t' := by
  intro a b c x y z ha hb hc
  have change (m m' a b c : C) (P : C → Prop) (hm : m' = m ∨ P m') :
      M m' a b c = M m a b c ∨ P (M m' a b c) := by
    rcases mode a b c with id|⟨v,hv⟩
    · simpa only [id] using hm
    · exact Or.inl ((hv _).trans (hv _).symm)
  rcases change _ _ a b c _ hs with e|hp
  · rcases change _ _ x y z _ ht with g|hq
    · rw [e,g]; exact h _ _ _ _ _ _ ha hb hc
    · exact Or.inr (Or.inr hq)
  · exact Or.inr (Or.inl hp)

lemma combine {R A B s t u v w q} (h : Accept R A B s t) (k : Accept R A B u v)
    (l : Accept R A B w q)
    (pa : (A s ∨ A u ∨ A w) → A (D s u w)) (pb : (B t ∨ B v ∨ B q) → B (D t v q)) :
    Accept R A B (D s u w) (D t v q) := by
  intro a b c x y z ha hb hc
  let safe := fun i j => R i j ∨ A i ∨ B j
  have H : safe (M s a b c) (M t x y z) := h _ _ _ _ _ _ ha hb hc
  have K : safe (M u a b c) (M v x y z) := k _ _ _ _ _ _ ha hb hc
  have L : safe (M w a b c) (M q x y z) := l _ _ _ _ _ _ ha hb hc
  change safe _ _
  rcases mode a b c with id|⟨p,ep⟩ <;> rcases mode x y z with jd|⟨r,er⟩
  · simp only [id,jd] at *
    by_cases ap : A s ∨ A u ∨ A w
    · exact Or.inr (Or.inl (pa ap))
    by_cases bp : B t ∨ B v ∨ B q
    · exact Or.inr (Or.inr (pb bp))
    simp only [safe] at H K L
    exact h _ _ _ _ _ _ (by tauto : R s t) (by tauto : R u v) (by tauto : R w q)
  · simp only [id,er] at *
    rcases selectD s u w with e|e|e <;> rw [e]
    exacts [H,K,L]
  · simp only [ep,jd] at *
    rcases selectD t v q with e|e|e <;> rw [e]
    exacts [H,K,L]
  · simpa only [ep,er] using H

end PEqualNP.Outside.L_lib_2885

set_option maxHeartbeats 2000000 in
open PEqualNP.Outside.L_lib_2885 in
theorem PEqualNP.Outside.L_lib_2885 : (∀ n : Nat, let I := Fin (n+1)
  let C := Fin 3
  let Tab := I → I → C → C → Prop
  let med := fun (m a b c : C) => if a = b ∨ a = c then a else if b = c then b else m
  let sym := fun (T : Tab) => (∀ i j a b, T i j a b ↔ T j i b a) ∧
    (∀ i a b, T i i a b → a = b)
  let step := fun (T : Tab) (i j : I) (s t : C) => T i j s t ∧
    ∀ k, ∃ u, T i k s u ∧ T k j u t
  ∀ (R : Tab) (H : Finset (I × C)) (L : I → C → Prop), sym R →
    let safe := fun i j a b => R i j a b ∨ (i,a) ∈ H ∨ (j,b) ∈ H
    let pairs : Tab := fun i j s t => (i = j → s = t) ∧ ∀ a b c x y z,
      R i j a x → R i j b y → R i j c z → safe i j (med s a b c) (med t x y z)
    let live := fun i s => L i s ∧ ∀ j, ∃ t, pairs i j s t
    let keep := fun i s => live i s ∧ ((∃ u, live i u ∧ (i,u) ∈ H) → (i,s) ∈ H)
    let T : Tab := fun i j s t => pairs i j s t ∧ keep i s ∧ keep j t
    let P : Tab := Nat.rec (motive := fun _ => Tab) T (fun _ U => step U) (9*(n+1)^2)
    (∃ (m : I → C) (K : Tab), sym K ∧ (∀ i, L i (m i)) ∧
      (∀ i j a b, R i j a b → K i j a b) ∧ (∀ i j a b, K i j a b → safe i j a b) ∧
      ∀ i j a b c x y z, K i j a x → K i j b y → K i j c z →
        K i j (med (m i) a b c) (med (m j) x y z)) ↔ ∃ s, P 0 0 s s) := by
  classical
  intro n I C Tab med sym step R H L hR safe pairs live keep T P
  have acc {i j : I} {s t : C} (hp : pairs i j s t) :
      Accept (R i j) (fun a => (i,a) ∈ H) (fun b => (j,b) ∈ H) s t := hp.2
  constructor
  · rintro ⟨m,K,_,hm,sub,sup,closed⟩
    have hp (i j : I) : pairs i j (m i) (m j) :=
      ⟨fun e => congrArg m e, fun a b c x y z ha hb hc =>
        sup _ _ _ _ (closed _ _ _ _ _ _ _ _ (sub _ _ _ _ ha) (sub _ _ _ _ hb) (sub _ _ _ _ hc))⟩
    have hl (i : I) : live i (m i) := ⟨hm i,fun j => ⟨_,hp i j⟩⟩
    have pick (i : I) : ∃ s, keep i s ∧ (s = m i ∨ (i,s) ∈ H) := by
      by_cases h : ∃ u, live i u ∧ (i,u) ∈ H
      · obtain ⟨u,hu,hh⟩ := h
        exact ⟨u,⟨hu,fun _ => hh⟩,Or.inr hh⟩
      · exact ⟨_,⟨hl i,fun e => (h e).elim⟩,Or.inl rfl⟩
    choose f hk hf using pick
    have all (k : Nat) : ∀ i j, U T k i j (f i) (f j) := by
      induction k with
      | zero =>
        intro i j
        exact ⟨⟨fun e => congrArg f e, upgrade (acc (hp i j)) (hf i) (hf j)⟩,hk i,hk j⟩
      | succ k ih => exact fun i j => ⟨ih i j,fun l => ⟨_,ih i l,ih l j⟩⟩
    refine ⟨f 0,?_⟩
    change U T (9*(n+1)^2) _ _ _ _
    apply all
  · rintro ⟨s,hs⟩
    have di : Diag T := fun _ _ _ h => h.1.1 rfl
    have sy : SymmT T := by
      intro i j a b h
      refine ⟨⟨fun e => (h.1.1 e.symm).symm,?_⟩,h.2.2,h.2.1⟩
      intro x y z d e f hx hy hz
      have hr := h.1.2 d e f x y z ((hR.1 ..).mpr hx) ((hR.1 ..).mpr hy) ((hR.1 ..).mpr hz)
      rcases hr with hr|hr|hr
      · exact Or.inl ((hR.1 ..).mp hr)
      · exact Or.inr (Or.inr hr)
      · exact Or.inr (Or.inl hr)
    have conserved {i : I} {a b c : C} (ha : keep i a) (hb : keep i b) (hc : keep i c) :
        keep i (D a b c) := by
      rcases selectD a b c with e|e|e <;> rw [e]
      exacts [ha,hb,hc]
    have marked {i : I} {a b c : C} (ha : keep i a) (hb : keep i b) (hc : keep i c)
        (h : (i,a) ∈ H ∨ (i,b) ∈ H ∨ (i,c) ∈ H) : (i,D a b c) ∈ H := by
      apply (conserved ha hb hc).2
      rcases h with h|h|h
      exacts [⟨a,ha.1,h⟩,⟨b,hb.1,h⟩,⟨c,hc.1,h⟩]
    have cl : Closed T := by
      intro i j a b c x y z A B E
      refine ⟨⟨?_,combine (acc A.1) (acc B.1) (acc E.1)
        (marked A.2.1 B.2.1 E.2.1) (marked A.2.2 B.2.2 E.2.2)⟩,
        conserved A.2.1 B.2.1 E.2.1,conserved A.2.2 B.2.2 E.2.2⟩
      intro e
      rw [A.1.1 e,B.1.1 e,E.1.1 e]
    obtain ⟨m,hm⟩ := solve (n := n) (R := T) (s := s) cl di sy hs
    let K : Tab := fun i j => hull (m i) (m j) (R i j)
    refine ⟨m,K,⟨?_,?_⟩,fun i => (hm i i).2.1.1.1,fun _ _ _ _ h => injectHull h,?_,?_⟩
    · have swap (i j : I) (a b : C) (h : K i j a b) : K j i b a := by
        obtain ⟨⟨y,hy⟩,⟨x,hx⟩,cuts⟩ := h
        refine ⟨⟨x,(hR.1 ..).mp hx⟩,⟨y,(hR.1 ..).mp hy⟩,?_⟩
        intro p q u v ne nv hp hu
        obtain ⟨d,e,hr,hd,he⟩ := cuts u v p q nv ne hu hp
        exact ⟨e,d,(hR.1 ..).mp hr,he,hd⟩
      exact fun i j a b => ⟨swap i j a b,swap j i b a⟩
    · intro i a b h
      obtain ⟨d,e,f,x,y,z,hd,he,hf,rfl,rfl⟩ := genHull h
      rw [hR.2 _ _ _ hd,hR.2 _ _ _ he,hR.2 _ _ _ hf]
    · intro i j a b h
      obtain ⟨d,e,f,x,y,z,hd,he,hf,rfl,rfl⟩ := genHull h
      exact (hm i j).1.2 _ _ _ _ _ _ hd he hf
    · exact fun _ _ _ _ _ _ _ _ A B E => hullClosed A B E
