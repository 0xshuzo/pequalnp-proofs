import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Star

namespace PEqualNP.Outside.L_meta_61204

open Finset

abbrev Col := Fin 3
abbrev Word (V : Type) := V → Col
abbrev Fn (V : Type) := Word V → ℤ

private inductive Deg {V : Type} : ℤ → Fn V → Prop
  | zero (d) : Deg d (fun _ => 0)
  | const (d c) : 0 ≤ d → Deg d (fun _ => c)
  | add {d f g} : Deg d f → Deg d g → Deg d (fun x => f x + g x)
  | scale {d f} (c : ℤ) : Deg d f → Deg d (fun x => c * f x)
  | coord {d f} (v : V) : Deg d f → Deg (d+1) (fun x => (x v).val * f x)
  | mono {d e f} : Deg d f → d ≤ e → Deg e f

private theorem nonneg {V d f} (p : @Deg V d f) (x) (hx : f x ≠ 0) : 0 ≤ d := by
  induction p with
  | zero => exact False.elim (hx rfl)
  | const => assumption
  | @add d f g hf hg ih jh =>
    by_cases h : f x = 0
    · exact jh (by simpa [h] using hx)
    · exact ih h
  | scale c hf ih => exact ih (right_ne_zero_of_mul hx)
  | coord v hf ih => have := ih (right_ne_zero_of_mul hx); omega
  | mono hf h ih => exact (ih hx).trans h

private def atC {V} [DecidableEq V] (v : V) (a : Col) (f : Fn V) : Fn V :=
  fun x => f (Function.update x v a)
private def diff {V} [DecidableEq V] (v : V) (a b : Col) (f : Fn V) : Fn V :=
  fun x => atC v a f x - atC v b f x
private def second {V} [DecidableEq V] (v : V) (f : Fn V) : Fn V :=
  fun x => atC v 0 f x - 2 * atC v 1 f x + atC v 2 f x

private theorem cuts {V} [DecidableEq V] (v : V) {d f} (p : @Deg V d f) :
    (∀ a, Deg d (atC v a f)) ∧
    (∀ a b, Deg (d-1) (diff v a b f)) ∧ Deg (d-2) (second v f) := by
  induction p with
  | zero d =>
    refine ⟨fun _ => .zero _, fun _ _ => ?_, ?_⟩
    · convert Deg.zero (V := V) (d-1) using 1; funext x; simp [diff, atC]
    · convert Deg.zero (V := V) (d-2) using 1; funext x; simp [second, atC]
  | const d c h =>
    refine ⟨fun _ => .const _ _ h, fun _ _ => ?_, ?_⟩
    · convert Deg.zero (V := V) (d-1) using 1; funext x; simp [diff, atC]
    · convert Deg.zero (V := V) (d-2) using 1
      funext x; simp [second, atC]; ring
  | @add d f g hf hg ih jh =>
    refine ⟨fun a => .add (ih.1 a) (jh.1 a), fun a b => ?_, ?_⟩
    · convert Deg.add (ih.2.1 a b) (jh.2.1 a b) using 1
      funext x; dsimp [diff, atC]; ring
    · convert Deg.add ih.2.2 jh.2.2 using 1
      funext x; dsimp [second, atC]; ring
  | @scale d f c hf ih =>
    refine ⟨fun a => .scale c (ih.1 a), fun a b => ?_, ?_⟩
    · convert Deg.scale c (ih.2.1 a b) using 1
      funext x; dsimp [diff, atC]; ring
    · convert Deg.scale c ih.2.2 using 1
      funext x; dsimp [second, atC]; ring
  | @coord d f w hf ih =>
    by_cases hw : w = v
    · subst w
      refine ⟨fun a => ?_, fun a b => ?_, ?_⟩
      · convert Deg.mono (Deg.scale a.val (ih.1 a)) (show d ≤ d+1 by omega) using 1
        funext x; simp [atC]
      · convert Deg.add (Deg.scale a.val (ih.1 a)) (Deg.scale (-(b.val : ℤ)) (ih.1 b)) using 1
        · omega
        · funext x; simp [diff, atC]; ring
      · convert Deg.scale 2 (ih.2.1 2 1) using 1
        · omega
        · funext x; simp [diff, second, atC]; ring
    · refine ⟨fun a => ?_, fun a b => ?_, ?_⟩
      · convert Deg.coord w (ih.1 a) using 1
        funext x; simp [atC, Function.update_of_ne hw]
      · convert Deg.coord w (ih.2.1 a b) using 1
        · omega
        · funext x; simp [diff, atC, Function.update_of_ne hw]; ring
      · convert Deg.coord w ih.2.2 using 1
        · omega
        · funext x; simp [second, atC, Function.update_of_ne hw]; ring
  | mono hf h ih =>
    exact ⟨fun a => .mono (ih.1 a) h, fun a b => .mono (ih.2.1 a b) (by omega),
      .mono ih.2.2 (by omega)⟩

private def Agree {V} (S : Finset V) (x y : Word V) := ∀ i, i ∉ S → x i = y i

private theorem boundary {V : Type} {G : SimpleGraph V} {S : Finset V} {i j : V}
    (p : G.Walk i j) (hi : i ∈ S) (hj : j ∉ S) :
    ∃ v ∈ S, ∃ w ∉ S, G.Adj v w := by
  induction p with
  | nil => contradiction
  | @cons a b c e p ih =>
    by_cases hb : b ∈ S
    · exact ih hb hj
    · exact ⟨a, hi, b, hb, e⟩

private theorem bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (z : Word V) (A : Finset (Word V)) (d : ℤ) (f : Fn V)
    (hf : Deg d f) (hne : A.Nonempty)
    (ha : ∀ x, x ∈ A ↔ Agree S x z ∧ f x ≠ 0)
    (hp : ∀ x ∈ A, ∀ v w, G.Adj v w → x v ≠ x w)
    (hr : ∀ i ∈ S, ∃ j ∉ S, G.Reachable i j) :
    2 ^ (2*(S.card : ℤ)-d).toNat ≤ A.card := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨i, hi⟩ := hs
    obtain ⟨j,hj,⟨p⟩⟩ := hr i hi
    obtain ⟨v,hv,w,hw,he⟩ := boundary p hi hj
    let B := fun a : Col => A.filter (fun x => x v = a)
    let u := fun a : Col => Function.update z v a
    let res := fun a : Col => atC v a f
    have slice (a : Col) (x : Word V) (hx : Agree (S.erase v) x (u a)) (b : Col) :
        res b x ≠ 0 ↔ Function.update x v b ∈ B b := by
      have hg : Agree S (Function.update x v b) z := by
        intro l hl
        have hlv : l ≠ v := by rintro rfl; contradiction
        simpa [u, Function.update_of_ne hlv] using hx l (by simp [hl])
      simp [B, ha, hg, res, atC]
    have fixed (a : Col) (x : Word V) (hx : x ∈ B a) : Agree (S.erase v) x (u a) := by
      obtain ⟨hm,hmv⟩ := mem_filter.mp hx
      intro l hl
      by_cases h : l = v
      · simpa [h,u] using hmv
      · simpa [u, Function.update_of_ne h] using ((ha x).mp hm).1 l (by simpa [h] using hl)
    have recB (a : Col) (d' : ℤ) (g : Fn V) (hg : Deg d' g) (hn : (B a).Nonempty)
        (eqv : ∀ x, Agree (S.erase v) x (u a) → (g x ≠ 0 ↔ res a x ≠ 0)) :
        2 ^ (2*((S.erase v).card : ℤ)-d').toNat ≤ (B a).card := by
      apply bound G (S.erase v) (u a) (B a) d' g hg hn
      · intro x
        have upd (hx : Agree (S.erase v) x (u a)) : Function.update x v a = x := by
          have h := hx v (by simp)
          simpa [u] using (Function.update_eq_self_iff.mpr (by simpa [u] using h.symm) : Function.update x v a = x)
        constructor
        · intro h
          have h' := fixed a x h
          exact ⟨h', (eqv x h').mpr ((slice a x h' a).mpr (by rwa [upd h']))⟩
        · rintro ⟨h,h'⟩
          simpa [upd h] using (slice a x h a).mp ((eqv x h).mp h')
      · intro x hx
        exact hp x (mem_filter.mp hx).1
      · intro l hl
        obtain ⟨t,ht,hh⟩ := hr l (mem_of_mem_erase hl)
        exact ⟨t,by simp [ht],hh⟩
    let b := z w
    have dead : B b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hm,hv'⟩ := mem_filter.mp hx
      exact hp x hm _ _ he (hv'.trans (((ha x).mp hm).1 w hw).symm)
    have hc := card_erase_add_one hv
    have cp := cuts v hf
    obtain ⟨x₀,h₀⟩ := hne
    let a := x₀ v
    have hn : (B a).Nonempty := ⟨x₀,mem_filter.mpr ⟨h₀,rfl⟩⟩
    by_cases alt : ∃ c ≠ a, (B c).Nonempty
    · obtain ⟨c,hca,hnc⟩ := alt
      have both (t : Col) (ht : (B t).Nonempty) :
          2 ^ (2*((S.erase v).card : ℤ)-(d-1)).toNat ≤ (B t).card := by
        apply recB t _ _ (cp.2.1 t b) ht
        intro x hx
        have hz : res b x = 0 := by simpa [dead] using (slice t x hx b).not
        change res t x - res b x ≠ 0 ↔ _
        rw [hz,sub_zero]
      have hd : Disjoint (B a) (B c) := disjoint_left.mpr fun _ H H' =>
        hca ((mem_filter.mp H').2.symm.trans (mem_filter.mp H).2)
      have hsum := card_le_card (show B a ∪ B c ⊆ A from union_subset (filter_subset ..) (filter_subset ..))
      rw [card_union_of_disjoint hd] at hsum
      have h₁ := both a hn
      have h₂ := both c hnc
      by_cases hh : 2*(S.card : ℤ)-d ≤ 0
      · simpa [Int.toNat_of_nonpos hh] using (card_pos.mpr ⟨x₀,h₀⟩ : 0 < A.card)
      · have ex : (2*(S.card : ℤ)-d).toNat = (2*((S.erase v).card : ℤ)-(d-1)).toNat + 1 := by omega
        rw [ex,pow_succ]; omega
    · have rs := recB a _ _ cp.2.2 hn
      have hr' : ∀ x, Agree (S.erase v) x (u a) → (second v f x ≠ 0 ↔ res a x ≠ 0) := by
        intro x hx
        have hz (t : Col) (h : t ≠ a) : res t x = 0 := by
          by_contra hh
          exact alt ⟨t,h,_,(slice a x hx t).mp hh⟩
        change res 0 x - 2*res 1 x + res 2 x ≠ 0 ↔ _
        generalize ha' : a = t at hz ⊢
        fin_cases t <;> simp_all
      have hh := (rs hr').trans (card_le_card (filter_subset ..))
      have ex : 2*(S.card : ℤ)-d = 2*((S.erase v).card : ℤ)-(d-2) := by omega
      rwa [ex]
  · obtain ⟨x,hx⟩ := hne
    have hd := nonneg hf x ((ha x).mp hx).2
    have hem : S = ∅ := not_nonempty_iff_eq_empty.mp hs
    simpa [hem,Int.toNat_of_nonpos (show -d ≤ 0 by omega)] using (card_pos.mpr ⟨x,hx⟩ : 0 < A.card)
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hv

private theorem mulDeg {V d e f g} (p : @Deg V d f) (q : Deg e g) :
    Deg (d+e) (fun x => f x * g x) := by
  induction p with
  | zero d => simpa using (Deg.zero (V := V) (d+e))
  | const d c h => exact .mono (.scale c q) (by omega)
  | add hf hg ih jh => simpa [add_mul] using Deg.add ih jh
  | scale c hf ih => simpa [mul_assoc] using Deg.scale c ih
  | @coord d f v hf ih =>
    simpa [mul_assoc,add_right_comm d 1 e] using Deg.coord v ih
  | mono hf h ih => exact ih.mono (by omega)

private theorem prodDeg {V I : Type} (s : Finset I) (w : I → ℕ) (g : I → Fn V)
    (hg : ∀ i ∈ s, Deg (w i) (g i)) :
    Deg ((∑ i ∈ s, w i : ℕ) : ℤ) (fun x => ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Deg.const (V := V) 0 1 (by decide)
  | insert a s hs ih =>
    simpa [hs] using mulDeg (hg a (by simp)) (ih (fun i hi => hg i (by simp [hi])))

private def valF {V : Type} (i : V) : Fn V := fun x => (x i).val

private theorem linear {V : Type} (v : V) : Deg 1 (valF v) := by
  unfold valF
  simpa [valF] using Deg.coord v (Deg.const (V := V) 0 1 (by decide))

private theorem minusDeg {V : Type} {d f g} (p : @Deg V d f) (q : Deg d g) :
    Deg d (fun x => f x - g x) := by simpa [sub_eq_add_neg] using Deg.add p (Deg.scale (-1) q)

private def Proper {V : Type} (G : SimpleGraph V) (t : Word V) :=
  ∀ v w, G.Adj v w → t v ≠ t w

private noncomputable def active {k h} (G : SimpleGraph (Fin k ⊕ Fin h)) := by
  classical
  exact G.edgeFinset.filter (fun e => ¬ ∃ i j : Fin k, e = s(Sum.inl i, Sum.inl j))

private noncomputable def valid {k h} (G : SimpleGraph (Fin k ⊕ Fin h))
    (x : Fin k → Col) (L : Fin h → Finset Col) := by
  classical
  exact univ.filter (fun t => Proper G t ∧ (∀ i, t (.inl i) = x i) ∧ ∀ v, t (.inr v) ∈ L v)

private theorem memValid {k h} (G : SimpleGraph (Fin k ⊕ Fin h)) (x : Fin k → Col)
    (L : Fin h → Finset Col) (t) : t ∈ valid G x L ↔ Proper G t ∧
      (∀ i, t (.inl i) = x i) ∧ ∀ v, t (.inr v) ∈ L v := by simp [valid]

private theorem lower {k h} (G : SimpleGraph (Fin k ⊕ Fin h)) (x : Fin k → Col)
    (L : Fin h → Finset Col) (hr : ∀ v : Fin h, ∃ i : Fin k, G.Reachable (.inr v) (.inl i))
    (hn : 0 < (valid G x L).card) :
    2^(2*h-((active G).card + ∑ i, (3-(L i).card))) ≤ (valid G x L).card := by
  classical
  let V := Fin k ⊕ Fin h
  let E := active G
  let edge := fun (e : Sym2 V) (t : Word V) => valF e.out.1 t - valF e.out.2 t
  let bad := fun i => (L i)ᶜ
  let miss := fun (i : Fin h) (a : Col) (t : Word V) => valF (.inr i) t - (a.val : ℤ)
  let f := fun t => (∏ e ∈ E, edge e t) * ∏ i, ∏ a ∈ bad i, miss i a t
  let D := E.card + ∑ i, (3-(L i).card)
  have bc (i) : (bad i).card = 3-(L i).card := by simp [bad,card_compl,Col]
  have hf : Deg (D : ℤ) f := by
    have h₁ := prodDeg E (fun _ => 1) edge (fun e _ => minusDeg (linear e.out.1) (linear e.out.2))
    have h₂ (i) := prodDeg (bad i) (fun _ => 1) (miss i) (fun a _ =>
      minusDeg (linear (V := V) (.inr i)) (Deg.const 1 (a.val : ℤ) (by decide)))
    have h₃ := prodDeg univ (fun i => 3-(L i).card) (fun i t => ∏ a ∈ bad i, miss i a t)
      (fun i _ => by simpa [bc] using h₂ i)
    simpa [D,f] using mulDeg h₁ h₃
  have edges (t : Word V) : (∏ e ∈ E, edge e t) ≠ 0 ↔
      ∀ e ∈ E, t e.out.1 ≠ t e.out.2 := by
    simp [prod_ne_zero_iff,edge,valF,sub_ne_zero,Fin.val_inj]
  have live (t : Word V) : f t ≠ 0 ↔
      (∀ e ∈ E, t e.out.1 ≠ t e.out.2) ∧ ∀ v, t (.inr v) ∈ L v := by
    simp only [f,mul_ne_zero_iff,edges,prod_ne_zero_iff,mem_univ,true_implies,
      miss,valF,sub_ne_zero,ne_eq,Int.natCast_inj,Fin.val_inj,bad,mem_compl]
    grind
  obtain ⟨z,hz⟩ := card_pos.mp hn
  have memV (t) : t ∈ valid G x L ↔ Proper G t ∧ (∀ i, t (.inl i) = x i) ∧ ∀ v, t (.inr v) ∈ L v := by
    simp [valid]
  obtain ⟨zp,zpin,_⟩ := (memV z).mp hz
  let S : Finset V := univ.map (Function.Embedding.inr)
  have right (v : Fin h) : (Sum.inr v : V) ∈ S := by simp [S]
  have left (i : Fin k) : (Sum.inl i : V) ∉ S := by simp [S]
  have pins (t : Word V) : Agree S t z ↔ ∀ i, t (.inl i) = x i := by
    constructor
    · exact fun ht i => (ht _ (left i)).trans (zpin i)
    · rintro ht (i|v) hm
      · exact (ht i).trans (zpin i).symm
      · exact (hm (right v)).elim
  have ha (t) : t ∈ valid G x L ↔ Agree S t z ∧ f t ≠ 0 := by
    rw [memV,pins,live]
    constructor
    · rintro ⟨ht,hx,hl⟩
      refine ⟨hx,fun e he => ht _ _ ?_,hl⟩
      change s(e.out.1,e.out.2) ∈ G.edgeSet
      apply G.mem_edgeFinset.mp
      rw [Sym2.mk_fst_out_snd_out]
      exact (mem_filter.mp he).1
    · rintro ⟨ht,he,hl⟩
      refine ⟨fun v w hadj => ?_,ht,hl⟩
      by_cases hh : ∃ i j : Fin k, s(v,w) = s(Sum.inl i, Sum.inl j)
      · obtain ⟨i,j,hij⟩ := hh
        rcases Sym2.eq_iff.mp hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
          simpa only [ht,← zpin] using zp _ _ hadj
      · let e := s(v,w)
        have hne := he e (mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj,hh⟩)
        rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out e) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · simpa [h₁,h₂] using hne
        · simpa [h₁,h₂] using Ne.symm hne
  have hb := bound G S z (valid G x L) D f hf ⟨z,hz⟩ ha
    (fun t ht => ((memV t).mp ht).1) (by
      rintro (i|v) hm
      · exact (left i hm).elim
      · obtain ⟨i,hi⟩ := hr v
        exact ⟨_,left i,hi⟩)
  have sc : S.card = h := by simp [S]
  rw [sc] at hb
  convert hb using 2
  dsimp [D,E]
  omega

private theorem sharp (h c : ℕ) (hc : c ≤ h) :
    ∃ (G : SimpleGraph (Fin 1 ⊕ Fin h)) (L : Fin h → Finset Col),
    G.IsTree ∧ (active G).card + ∑ i, (3-(L i).card) = h+c ∧
      (valid G (fun _ => 0) L).card = 2^(h-c) := by
  classical
  let r : Fin 1 ⊕ Fin h := .inl 0
  let G := SimpleGraph.starGraph r
  let L := fun i : Fin h => if i.val < c then ({0,1} : Finset Col) else univ
  have tree := SimpleGraph.isTree_starGraph r
  refine ⟨G,L,tree,?_,?_⟩
  · have eqE : active G = G.edgeFinset := by
      ext e
      simp only [active,mem_filter,SimpleGraph.mem_edgeFinset,and_iff_left_iff_imp]
      rintro he ⟨i,j,rfl⟩
      have hne : G.Adj (.inl i) (.inl j) := he
      exact hne.ne (congrArg Sum.inl (Subsingleton.elim i j))
    have cnt := tree.card_edgeFinset
    change G.edgeFinset.card + 1 = _ at cnt
    simp only [Fintype.card_sum,Fintype.card_fin] at cnt
    have loss (i : Fin h) : 3-(L i).card = if i.val < c then 1 else 0 := by
      by_cases h' : i.val < c <;> simp [L,h',Col]
    rw [eqE]
    simp_rw [loss]
    rw [sum_boole,Fin.card_filter_val_lt, Nat.min_eq_right hc]
    simp only [Nat.cast_id]
    omega
  · let sets : Fin 1 ⊕ Fin h → Finset Col := Sum.elim (fun _ => {0}) (fun i => (L i).erase 0)
    have eqA : valid G (fun _ => 0) L = Fintype.piFinset sets := by
      ext t
      simp only [valid,mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
      constructor
      · rintro ⟨hp,hx,hl⟩ (i|v)
        · simpa [sets] using hx i
        · have he : G.Adj (.inr v) r := by simp [G,r]
          have hne := hp _ _ he
          exact mem_erase.mpr ⟨by simpa [r,hx] using hne,hl v⟩
      · intro hm
        have h₁ (i : Fin 1) : t (.inl i) = 0 := by simpa [sets] using hm (.inl i)
        have h₂ (v : Fin h) : t (.inr v) ≠ 0 ∧ t (.inr v) ∈ L v := mem_erase.mp (hm (.inr v))
        refine ⟨?_,h₁,fun v => (h₂ v).2⟩
        rintro (i|v) (j|w) he
        · exact False.elim (he.ne (congrArg Sum.inl (Subsingleton.elim i j)))
        · rw [h₁]; exact (h₂ w).1.symm
        · rw [h₁]; exact (h₂ v).1
        · simp [G,r] at he
    have size (i : Fin h) : ((L i).erase 0).card = if i.val < c then 1 else 2 := by
      by_cases h' : i.val < c <;> simp [L,h',Col,card_erase_of_mem]
    have small : (univ.filter (fun i : Fin h => i.val < c)).card = c := by
      rw [Fin.card_filter_val_lt,Nat.min_eq_right hc]
    rw [eqA,Fintype.card_piFinset,Fintype.prod_sum_type]
    simp only [sets,Sum.elim_inl,Sum.elim_inr,card_singleton,prod_const_one,one_mul,size]
    rw [prod_ite]
    have partition := card_filter_add_card_filter_not (s := (univ : Finset (Fin h))) (fun i => i.val < c)
    simp only [small,not_lt,card_univ,Fintype.card_fin] at partition
    simp
    omega

end PEqualNP.Outside.L_meta_61204

theorem PEqualNP.Outside.L_meta_61204 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let C := Fin 3
let count := fun (k h : ℕ) (G : SimpleGraph (Fin k ⊕ Fin h))
    (x : Fin k → C) (L : Fin h → Finset C) =>
  ((Finset.univ : Finset ((Fin k ⊕ Fin h) → C)).filter (fun t =>
    (∀ v w, G.Adj v w → t v ≠ t w) ∧
    (∀ i, t (Sum.inl i) = x i) ∧ ∀ v, t (Sum.inr v) ∈ L v)).card
let cost := fun (k h : ℕ) (G : SimpleGraph (Fin k ⊕ Fin h)) (L : Fin h → Finset C) =>
  (G.edgeFinset.filter (fun e => ¬ ∃ i j : Fin k, e = s(Sum.inl i, Sum.inl j))).card +
    ∑ v : Fin h, (3-(L v).card)
(∀ k h : ℕ, ∀ (G : SimpleGraph (Fin k ⊕ Fin h)) (x : Fin k → C) (L : Fin h → Finset C),
  (∀ v : Fin h, ∃ i : Fin k, G.Reachable (Sum.inr v) (Sum.inl i)) →
  0 < count k h G x L → 2^(2*h-cost k h G L) ≤ count k h G x L) ∧
∀ h c : ℕ, c ≤ h →
  ∃ (G : SimpleGraph (Fin 1 ⊕ Fin h)) (L : Fin h → Finset C),
    G.IsTree ∧ cost 1 h G L = h+c ∧ count 1 h G (fun _ => 0) L = 2^(h-c)) := by
  intro C count cost
  have counts (k h) (G : SimpleGraph (Fin k ⊕ Fin h)) (x : Fin k → C) (L : Fin h → Finset C) :
      count k h G x L = (L_meta_61204.valid G x L).card := by
    apply congrArg Finset.card
    ext t
    rw [L_meta_61204.memValid]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,L_meta_61204.Proper]
  have costs (k h) (G : SimpleGraph (Fin k ⊕ Fin h)) (L : Fin h → Finset C) :
      cost k h G L = (L_meta_61204.active G).card + ∑ i, (3-(L i).card) := by
    dsimp only [cost]
    apply congrArg (fun n => n + ∑ i, (3-(L i).card))
    apply congrArg Finset.card
    ext e
    simp [L_meta_61204.active]
  simp only [counts,costs]
  exact ⟨fun _ _ G x L => L_meta_61204.lower G x L, L_meta_61204.sharp⟩
