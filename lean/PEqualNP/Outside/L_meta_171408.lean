import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171408_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Classical

abbrev Fn := (ℕ → Bool) → Bool

abbrev Ent := Fn × Fn × Fn × Bool

def bop (a p q : Bool) : Bool := if a then p && q else p || q

def Triv (f : Fn) : Prop := (∃ c : Bool, f = fun _ => c) ∨ ∃ i : ℕ, f = fun y => y i

def Src (L : List Ent) (u : Fn) : Prop := Triv u ∨ ∃ d ∈ L, d.1 = u

def Valid : List Ent → Prop
  | [] => True
  | e :: L => Valid L ∧ e.1 = (fun y => bop e.2.2.2 (e.2.1 y) (e.2.2.1 y)) ∧
      Src L e.2.1 ∧ Src L e.2.2.1

def Red (L : List Ent) : Prop :=
  Valid L ∧ (∀ e ∈ L, ¬ Triv e.1) ∧ (L.map Prod.fst).Nodup

theorem valid_append : ∀ (A B : List Ent), Valid (A ++ B) → Valid B := by
  intro A
  induction A with
  | nil => intro B h; exact h
  | cons e A ih => intro B h; exact ih B h.1

theorem valid_mid (A : List Ent) (e : Ent) (B : List Ent) (h : Valid (A ++ e :: B)) :
    e.1 = (fun y => bop e.2.2.2 (e.2.1 y) (e.2.2.1 y)) ∧ Src B e.2.1 ∧ Src B e.2.2.1 :=
  (valid_append A (e :: B) h).2

theorem mem_split {α : Type} {e : α} : ∀ {L : List α}, e ∈ L → ∃ A B, L = A ++ e :: B := by
  intro L h
  exact List.append_of_mem h

theorem chain (Pr : Fn → Prop)
    (hb : ∀ (a : Bool) (u v : Fn), Pr u → Pr v → Pr (fun y => bop a (u y) (v y))) :
    ∀ L : List Ent, Valid L →
      (∀ e ∈ L, Pr e.1 ∨ ((Triv e.2.1 → Pr e.2.1) ∧ (Triv e.2.2.1 → Pr e.2.2.1))) →
      ∀ e ∈ L, Pr e.1 := by
  intro L
  induction L with
  | nil => intro _ _ e he; simp at he
  | cons e0 L ih =>
    intro hV hyp e he
    have ihL := ih hV.1 (fun e he => hyp e (List.mem_cons_of_mem _ he))
    rcases List.mem_cons.mp he with rfl | he
    · rcases hyp e (List.mem_cons_self) with h | ⟨h1, h2⟩
      · exact h
      · obtain ⟨-, hf, hu, hv⟩ := hV
        have pu : Pr e.2.1 := by
          rcases hu with ht | ⟨d, hd, hdu⟩
          · exact h1 ht
          · rw [← hdu]; exact ihL d hd
        have pv : Pr e.2.2.1 := by
          rcases hv with ht | ⟨d, hd, hdv⟩
          · exact h2 ht
          · rw [← hdv]; exact ihL d hd
        rw [hf]; exact hb _ _ _ pu pv
    · exact ihL e he

theorem pruneE : ∀ M : List Ent, Valid M → ∃ L' : List Ent, Red L' ∧ L'.length ≤ M.length ∧
    (∀ e ∈ M, Triv e.1 ∨ ∃ d ∈ L', d.1 = e.1) ∧ (∀ d ∈ L', d ∈ M) := by
  intro M
  induction M with
  | nil => intro _; exact ⟨[], ⟨trivial, by simp, by simp⟩, le_refl _, by simp, by simp⟩
  | cons e M ih =>
    intro hV
    obtain ⟨L', hR, hlen, hcov, hsub⟩ := ih hV.1
    by_cases hx : Triv e.1 ∨ ∃ d ∈ L', d.1 = e.1
    · refine ⟨L', hR, by simp; omega, ?_, fun d hd => List.mem_cons_of_mem _ (hsub d hd)⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hx
      · exact hcov e' he'
    · have hsrc : ∀ u : Fn, Src M u → Src L' u := by
        intro u hu
        rcases hu with ht | ⟨d, hd, hdu⟩
        · exact Or.inl ht
        · rcases hcov d hd with ht | ⟨d', hd', hdd⟩
          · exact Or.inl (hdu ▸ ht)
          · exact Or.inr ⟨d', hd', hdd.trans hdu⟩
      refine ⟨e :: L', ⟨⟨hR.1, hV.2.1, hsrc _ hV.2.2.1, hsrc _ hV.2.2.2⟩, ?_, ?_⟩,
        by simp; omega, ?_, ?_⟩
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact fun ht => hx (Or.inl ht)
        · exact hR.2.1 e' he'
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hR.2.2⟩
        intro hmem
        obtain ⟨d, hd, hde⟩ := List.mem_map.mp hmem
        exact hx (Or.inr ⟨d, hd, hde⟩)
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact Or.inr ⟨e', List.mem_cons_self, rfl⟩
        · rcases hcov e' he' with ht | ⟨d, hd, hdd⟩
          · exact Or.inl ht
          · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, hdd⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub d hd)

abbrev Proj (x : ℕ) : Fn := fun y => y x

def Mono (f : Fn) : Prop :=
  ∀ y y' : ℕ → Bool, (∀ k, y k = true → y' k = true) → f y = true → f y' = true

theorem bop_mono : ∀ a p q p' q' : Bool, (p = true → p' = true) → (q = true → q' = true) →
    bop a p q = true → bop a p' q' = true := by decide

theorem triv_mono {f : Fn} (h : Triv f) : Mono f := by
  rcases h with ⟨c, rfl⟩ | ⟨k, rfl⟩
  · intro y y' _ h; exact h
  · intro y y' hy h; exact hy k h

def Reads (e : Ent) (f : Fn) : Prop := e.2.1 = f ∨ e.2.2.1 = f

theorem mono_ent {L : List Ent} (hv : Valid L) {e : Ent} (he : e ∈ L) : Mono e.1 :=
  chain Mono (fun a _ _ hu hw y z h => bop_mono a _ _ _ _ (hu y z h) (hw y z h))
    L hv (fun _ _ => Or.inr ⟨triv_mono, triv_mono⟩) e he

def pt (a i : ℕ) := decide (i = a)
def pr (a b i : ℕ) := decide (i = a ∨ i = b)

def Away (x : ℕ) (y z : ℕ → Bool) : Prop := ∀ i, i ≠ x → y i = z i

theorem pair_away (x p : ℕ) : Away x (pt p) (pr x p) := by
  intro i hi
  simp [pt, pr, hi]

theorem agree_triv {x : ℕ} {y z : ℕ → Bool} (ha : Away x y z) {f : Fn}
    (ht : Triv f) (hne : f ≠ Proj x) : f y = f z := by
  rcases ht with ⟨b, rfl⟩ | ⟨i, rfl⟩
  · rfl
  · exact ha i (by rintro rfl; exact hne rfl)

theorem oldest {α : Type} (P : α → Prop) : ∀ L : List α, (∃ e ∈ L, P e) →
    ∃ A w B, L = A ++ w :: B ∧ P w ∧ ∀ d ∈ B, ¬ P d := by
  intro L
  induction L with
  | nil => simp
  | cons e L ih =>
    intro h
    by_cases hL : ∃ d ∈ L, P d
    · obtain ⟨A,w,B,he,hw,hB⟩ := ih hL
      exact ⟨e :: A,w,B,by rw [he]; rfl,hw,hB⟩
    · obtain ⟨w,hw,hp⟩ := h
      rcases List.mem_cons.mp hw with rfl | hm
      · exact ⟨[],w,L,rfl,hp,fun d hd hh => hL ⟨d,hd,hh⟩⟩
      · exact False.elim (hL ⟨w,hm,hp⟩)

theorem bop_comm : ∀ a p q : Bool, bop a p q = bop a q p := by decide

theorem proj_inj : Function.Injective Proj := by
  intro a b h
  have eq := congrFun h (pt a)
  simpa [pt,eq_comm] using eq

theorem agree_outside {D : Finset Fn} {y z : ℕ → Bool}
    (ht : ∀ f, Triv f → f ∉ D → f y = f z) :
    ∀ L : List Ent, Valid L →
    (∀ e ∈ L, e.1 ∉ D → e.1 y = e.1 z ∨
      ((e.2.1 ∈ D → e.2.1 y = e.2.1 z) ∧
       (e.2.2.1 ∈ D → e.2.2.1 y = e.2.2.1 z))) →
    ∀ f, Src L f → f ∉ D → f y = f z := by
  intro L
  induction L with
  | nil =>
    intro _ _ f hs h
    rcases hs with htr | ⟨d,hd,-⟩
    · exact ht f htr h
    · simp at hd
  | cons w B ih =>
    intro hv he f hs hf
    have tail := ih hv.1 (fun d hd => he d (List.mem_cons_of_mem _ hd))
    rcases hs with htr | ⟨d,hd,rfl⟩
    · exact ht f htr hf
    rcases List.mem_cons.mp hd with rfl | hd
    · rcases he d List.mem_cons_self hf with h | ⟨hu,hv'⟩
      · exact h
      have operand (v : Fn) (hs : Src B v) (h : v ∈ D → v y = v z) : v y = v z := by
        by_cases hm : v ∈ D
        · exact h hm
        · exact tail v hs hm
      have eq := congrArg₂ (bop d.2.2.2) (operand _ hv.2.2.1 hu) (operand _ hv.2.2.2 hv')
      simpa only [hv.2.1] using eq
    · exact tail _ (Or.inr ⟨d,hd,rfl⟩) hf

theorem cut_agree {D : Finset Fn} {x : ℕ} {y z : ℕ → Bool} {L : List Ent}
    (hv : Valid L) (hx : Proj x ∈ D) (ha : Away x y z)
    (h : ∀ e ∈ L, e.1 ∉ D → ∀ d ∈ D, Reads e d → e.1 y = e.1 z) :
    ∀ f, Src L f → f ∉ D → f y = f z := by
  apply agree_outside (fun f ht hn => agree_triv ha ht (by rintro rfl; exact hn hx)) L hv
  intro e he hn
  by_cases hu : e.2.1 ∈ D
  · exact Or.inl (h e he hn _ hu (Or.inl rfl))
  by_cases hw : e.2.2.1 ∈ D
  · exact Or.inl (h e he hn _ hw (Or.inr rfl))
  exact Or.inr ⟨fun hm => (hu hm).elim, fun hm => (hw hm).elim⟩

def Sol (f : Fn) (L : List Ent) : Prop := Valid L ∧ Src L f

def activeVerts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  Finset.univ.filter fun a => ∃ b, G.Adj a b

theorem mem_active {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : Fin n} :
    a ∈ activeVerts G ↔ ∃ b, G.Adj a b := by simp [activeVerts]

abbrev Forest {n : ℕ} (G : SimpleGraph (Fin n)) :=
  ∀ S : Finset (Fin n), S.Nonempty →
    ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b → a = b

theorem noRing4 {n} {G : SimpleGraph (Fin n)} (hf : Forest G)
    {a b c d : Fin n}
    (ha : G.Adj a b) (da : d ≠ b)
    (hb : G.Adj b c) (db : a ≠ c)
    (hc : G.Adj c d) (dc : b ≠ d)
    (hd : G.Adj d a) (dd : c ≠ a) : False := by
  let S : Finset (Fin n) := {a, b, c, d}
  obtain ⟨v,hv,h⟩ := hf S ⟨a,by simp [S]⟩
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact da (h d (by simp [S]) b (by simp [S]) hd.symm ha)
  · exact db (h a (by simp [S]) c (by simp [S]) ha.symm hb)
  · exact dc (h b (by simp [S]) d (by simp [S]) hb.symm hc)
  · exact dd (h c (by simp [S]) a (by simp [S]) hc.symm hd)

def cutVertex {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∧ a ≠ v ∧ b ≠ v
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem cut_active_subset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    [DecidableRel (cutVertex G v).Adj] : activeVerts (cutVertex G v) ⊆ activeVerts G := by
  intro a ha
  obtain ⟨b,hab⟩ := mem_active.1 ha
  exact mem_active.2 ⟨b,hab.1⟩

theorem cut_center_inactive {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    [DecidableRel (cutVertex G v).Adj] : v ∉ activeVerts (cutVertex G v) := by
  intro h
  obtain ⟨_,h⟩ := mem_active.1 h
  exact h.2.1 rfl

theorem cut_decreases {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n)
    (huv : G.Adj u v) [DecidableRel (cutVertex G v).Adj] :
    (activeVerts (cutVertex G v)).card < (activeVerts G).card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset (cut_active_subset G v)).2
    ⟨v,mem_active.2 ⟨u,huv.symm⟩,cut_center_inactive G v⟩)

def FreshPairs {α : Type} : List (α × α) → Prop
  | [] => True
  | (a,b) :: F => a ≠ b ∧ (∀ p ∈ F, p.1 ≠ a ∧ p.2 ≠ a) ∧ FreshPairs F

theorem cut_forest {n} {G : SimpleGraph (Fin n)} (hf : Forest G) (v : Fin n) :
    Forest (cutVertex G v) := by
  intro S hS
  obtain ⟨w,hw,h⟩ := hf S hS
  exact ⟨w,hw,fun a ha b hb h₁ h₂ => h a ha b hb h₁.1 h₂.1⟩

def Apart {α : Type} (p q : α × α) := p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

theorem matched_cover {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hf : Forest G) :
    ∃ (M : Finset (Fin n × Fin n)) (T : Finset (Fin n)),
      (∀ p ∈ M, G.Adj p.1 p.2) ∧ (∀ p ∈ M, ∀ q ∈ M, p ≠ q → Apart p q) ∧
      (∀ a b, G.Adj a b → a ∈ T ∨ b ∈ T) ∧ T.card ≤ M.card := by
  classical
  by_cases h : ∃ a b, G.Adj a b
  swap
  · exact ⟨∅,∅,by simp,by simp,fun a b hh => (h ⟨a,b,hh⟩).elim,by simp⟩
  obtain ⟨a,b,hab⟩ := h
  obtain ⟨v,hv,leaf⟩ := hf (activeVerts G) ⟨a,mem_active.2 ⟨b,hab⟩⟩
  obtain ⟨p,hp⟩ := mem_active.1 hv
  have only (w) (hw : G.Adj v w) : w = p :=
    leaf w (mem_active.2 ⟨v,hw.symm⟩) p (mem_active.2 ⟨v,hp.symm⟩) hw hp
  obtain ⟨M,T,edges,sep,cov,bd⟩ := matched_cover (cutVertex G p) (cut_forest hf p)
  have dis (q) (hq : q ∈ M) : Apart (v,p) q := by
    obtain ⟨he,h₁,h₂⟩ := edges q hq
    change v ≠ q.1 ∧ v ≠ q.2 ∧ p ≠ q.1 ∧ p ≠ q.2
    exact ⟨fun h => h₂ (only _ (by rwa [h])),fun h => h₁ (only _ (by rw [h]; exact he.symm)),
      h₁.symm,h₂.symm⟩
  refine ⟨insert (v,p) M,insert p T,?_,?_,?_,?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp
    · exact (edges q hq).1
  · intro q hq r hr ne
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact dis r ((Finset.mem_insert.mp hr).resolve_left ne.symm)
    rcases Finset.mem_insert.mp hr with rfl | hr
    · have := dis q hq
      unfold Apart at *
      grind
    · exact sep q hq r hr ne
  · intro x y h
    by_cases hx : x = p
    · simp [hx]
    by_cases hy : y = p
    · simp [hy]
    simpa [hx,hy] using cov x y ⟨h,hx,hy⟩
  · have hn : (v,p) ∉ M := fun h => (edges _ h).2.2 rfl
    rw [Finset.card_insert_of_notMem hn]
    exact (Finset.card_insert_le _ _).trans (by omega)
termination_by (activeVerts G).card
decreasing_by
  classical
  exact cut_decreases G v p hp

def Bundle (f : Fn) (L : List Ent) (T : List Fn) : Prop :=
  Valid L ∧ (∀ t ∈ T, Src L t) ∧ ∀ y, f y = true ↔ ∃ t ∈ T, t y = true

def Best (f : Fn) (s : ℕ) (L : List Ent) : Prop :=
  ∀ M T, Bundle f M T → M.length + T.length ≤ s → L.length ≤ M.length

theorem best_bundle {f : Fn} {B : List Ent} (sol : Sol f B) :
    ∃ L T, Red L ∧ Bundle f L T ∧ L.length + T.length ≤ B.length + 1 ∧
      Best f (B.length + 1) L := by
  classical
  let P (k : ℕ) := ∃ L T, Bundle f L T ∧ L.length + T.length ≤ B.length + 1 ∧ L.length = k
  have ex : ∃ k, P k := ⟨_,B,[f],⟨sol.1,by simpa using sol.2,by simp⟩,by simp,rfl⟩
  obtain ⟨M,T,hb,hlen,he⟩ := Nat.find_spec ex
  obtain ⟨L,hr,hl,cov,-⟩ := pruneE M hb.1
  refine ⟨L,T,hr,⟨hr.1,?_,hb.2.2⟩,by omega,?_⟩
  · intro t ht
    rcases hb.2.1 t ht with h | ⟨d,hd,rfl⟩
    · exact Or.inl h
    · exact cov _ hd
  · intro N U hN hU
    have := Nat.find_min' ex (show P N.length from ⟨N,U,hN,hU,rfl⟩)
    omega

abbrev Zero : Fn := fun _ => false

def Below (g f : Fn) := ∀ y, g y = true → f y = true

def Masked (w f g : Fn) :=
  Below g f ∧ (∀ y, w y = false → g y = f y) ∧ (f = w → g = Zero)

theorem masked_zero (w : Fn) : Masked w w Zero :=
  ⟨fun _ h => (Bool.false_ne_true h).elim,fun _ h => h.symm,fun _ => rfl⟩

theorem src_cons {L : List Ent} (e : Ent) {u : Fn} (hu : Src L u) : Src (e :: L) u := by
  rcases hu with ht | ⟨d,hd,eq⟩
  · exact Or.inl ht
  · exact Or.inr ⟨d,List.mem_cons_of_mem _ hd,eq⟩

theorem put_masked {w : Fn} {e : Ent} {u v : Fn} {M : List Ent} (hm : Valid M)
    (he : e.1 = fun y => bop e.2.2.2 (e.2.1 y) (e.2.2.1 y))
    (su : Src M u) (sv : Src M v) (hu : Masked w e.2.1 u) (hv : Masked w e.2.2.1 v) :
    ∃ N, Valid N ∧ (∀ f, Src M f → Src N f) ∧ N.length ≤ M.length + 1 ∧
      (Reads e w → N.length ≤ M.length) ∧ ∃ g, Src N g ∧ Masked w e.1 g := by
  classical
  by_cases h : e.1 = w
  · exact ⟨M,hm,fun _ => id,by omega,fun _ => le_rfl,Zero,Or.inl (Or.inl ⟨false,rfl⟩),
      h ▸ masked_zero w⟩
  let g : Fn := fun y => bop e.2.2.2 (u y) (v y)
  have hg : Masked w e.1 g := by
    refine ⟨fun y hy => ?_,fun y hy => ?_,fun eq => (h eq).elim⟩
    · rw [he]
      exact bop_mono _ _ _ _ _ (hu.1 y) (hv.1 y) hy
    · rw [he]; exact congrArg₂ (bop e.2.2.2) (hu.2.1 y hy) (hv.2.1 y hy)
  by_cases read : Reads e w
  · have sg : Src M g := by
      rcases read with h₁ | h₂
      · have eq := hu.2.2 h₁
        cases op : e.2.2.2
        · simpa [g,op,bop,eq,Zero] using sv
        · exact Or.inl (Or.inl ⟨false,by simp [g,op,bop,eq,Zero]⟩)
      · have eq := hv.2.2 h₂
        cases op : e.2.2.2
        · simpa [g,op,bop,eq,Zero] using su
        · exact Or.inl (Or.inl ⟨false,by simp [g,op,bop,eq,Zero]⟩)
    exact ⟨M,hm,fun _ => id,by omega,fun _ => le_rfl,g,sg,hg⟩
  let d : Ent := (g,u,v,e.2.2.2)
  exact ⟨d :: M,⟨hm,rfl,su,sv⟩,fun _ => src_cons _,by simp,fun h => (read h).elim,
    g,Or.inr ⟨d,List.mem_cons_self,rfl⟩,hg⟩

theorem mask_down (w : Fn) (B : List Ent) (sw : Src B w) (A : List Ent)
    (valid : Valid (A ++ B)) :
    ∃ M, Valid M ∧ Src M w ∧ M.length ≤ (A ++ B).length ∧
      ((∃ e ∈ A, Reads e w) → M.length < (A ++ B).length) ∧
      ∀ f, Src (A ++ B) f → ∃ g, Src M g ∧ Masked w f g := by
  induction A with
  | nil =>
    refine ⟨B,valid,sw,le_rfl,by simp,?_⟩
    intro f sf
    by_cases h : f = w
    · subst f
      exact ⟨Zero,Or.inl (Or.inl ⟨false,rfl⟩),masked_zero w⟩
    · exact ⟨f,sf,fun _ => id,fun _ _ => rfl,fun eq => (h eq).elim⟩
  | cons e A ih =>
    obtain ⟨M,hm,hw,bound,strict,src⟩ := ih valid.1
    obtain ⟨u,su,hu⟩ := src _ valid.2.2.1
    obtain ⟨v,sv,hv⟩ := src _ valid.2.2.2
    obtain ⟨N,hn,sub,hl,drop,g,sg,hg⟩ := put_masked hm valid.2.1 su sv hu hv
    refine ⟨N,hn,sub _ hw,?_,?_,?_⟩
    · simp only [List.cons_append,List.length_cons]; omega
    · rintro ⟨d,hd,hh⟩
      simp only [List.cons_append,List.length_cons]
      rcases List.mem_cons.mp hd with rfl | hd
      · have := drop hh; omega
      · have := strict ⟨d,hd,hh⟩; omega
    · intro f sf
      have lift (hs : Src (A ++ B) f) : ∃ g, Src N g ∧ Masked w f g := by
        obtain ⟨v,sv,hv⟩ := src _ hs
        exact ⟨v,sub _ sv,hv⟩
      rcases sf with ht | ⟨d,hd,rfl⟩
      · exact lift (Or.inl ht)
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨g,sg,hg⟩
      · exact lift (Or.inr ⟨d,hd,rfl⟩)

theorem safe_unread {f : Fn} {s : ℕ} {L : List Ent} {T : List Fn}
    (hb : Bundle f L T) (bd : L.length + T.length ≤ s) (best : Best f s L)
    {A B : List Ent} (eq : L = A ++ B) {w : Fn} (sw : Src B w) (safe : Below w f) :
    ∀ e ∈ A, ¬ Reads e w := by
  classical
  intro e he read
  subst L
  obtain ⟨M,vm,sm,_,lt,src⟩ := mask_down w B sw A hb.1
  have hl := lt ⟨e,he,read⟩
  let g (t : Fn) := if h : Src (A ++ B) t then (src t h).choose else Zero
  have spec (t) (ht : t ∈ T) : Src M (g t) ∧ Masked w t (g t) := by
    simpa [g,hb.2.1 t ht] using (src t (hb.2.1 t ht)).choose_spec
  let U := w :: T.map g
  have hU : Bundle f M U := by
    refine ⟨vm,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact sm
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
      exact (spec d hd).1
    · intro y
      constructor
      · intro on
        cases hw : w y
        · obtain ⟨t,ht,on⟩ := (hb.2.2 y).1 on
          exact ⟨g t,List.mem_cons_of_mem _ (List.mem_map_of_mem ht),
            ((spec t ht).2.2.1 y hw).trans on⟩
        · exact ⟨w,List.mem_cons_self,hw⟩
      · rintro ⟨t,ht,on⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · exact safe y on
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
        exact (hb.2.2 y).2 ⟨d,hd,(spec d hd).2.1 y on⟩
  have := best M U hU (by simp only [U,List.length_cons,List.length_map]; omega)
  omega

def Link (L : List Ent) (u v : Fn) := ∃ e ∈ L, Reads e u ∧ e.1 = v

abbrev Reaches (L : List Ent) := Relation.ReflTransGen (Link L)

def rank [DecidableEq Fn] : List Ent → Fn → ℕ
  | [],_ => 0
  | e :: B,f => if e.1 = f then B.length + 1 else rank B f

theorem red_tail {e : Ent} {L : List Ent} (hr : Red (e :: L)) : Red L :=
  ⟨hr.1.1,fun d hd => hr.2.1 d (List.mem_cons_of_mem _ hd),(List.nodup_cons.mp hr.2.2).2⟩

theorem red_new {e : Ent} {L : List Ent} (hr : Red (e :: L)) : ¬ Src L e.1 := by
  rintro (ht | ⟨d,hd,eq⟩)
  · exact hr.2.1 _ List.mem_cons_self ht
  · exact (List.nodup_cons.mp hr.2.2).1 (List.mem_map.mpr ⟨d,hd,eq⟩)

theorem source_operand {L : List Ent} (hv : Valid L) {e : Ent} (he : e ∈ L)
    {u : Fn} (hu : Reads e u) : Src L u := by
  obtain ⟨A,B,rfl⟩ := mem_split he
  have hh := (valid_mid A e B hv).2
  have src : Src B u := hu.elim (fun h => h ▸ hh.1) (fun h => h ▸ hh.2)
  rcases src with h | ⟨d,hd,eq⟩
  · exact Or.inl h
  · exact Or.inr ⟨d,List.mem_append_right _ (List.mem_cons_of_mem _ hd),eq⟩

theorem ent_eq {L : List Ent} (hv : Valid L) {e : Ent} (he : e ∈ L) :
    e.1 = fun y => bop e.2.2.2 (e.2.1 y) (e.2.2.1 y) := by
  obtain ⟨A,B,rfl⟩ := mem_split he
  exact (valid_mid A e B hv).1

theorem src_mono {L : List Ent} (hv : Valid L) {u : Fn} (hu : Src L u) : Mono u := by
  rcases hu with h | ⟨d,hd,rfl⟩
  · exact triv_mono h
  · exact mono_ent hv hd

theorem safe_sink {f : Fn} {s} {L : List Ent} {T} (hb : Bundle f L T)
    (bd : L.length + T.length ≤ s) (best : Best f s L) {u v : Fn}
    (safe : Below u f) : ¬ Link L u v := by
  rintro ⟨e,he,hu,-⟩
  obtain ⟨A,B,eq⟩ := mem_split he
  have hh := (valid_mid A e B (eq ▸ hb.1)).2
  have sw : Src B u := hu.elim (fun h => h ▸ hh.1) (fun h => h ▸ hh.2)
  exact safe_unread hb bd best (A := A ++ [e]) (B := B) (by simpa using eq) sw safe
    e (by simp) hu

theorem sink_reach {L : List Ent} {u t : Fn} (sink : ∀ v, ¬ Link L u v)
    (h : Reaches L u t) : u = t := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact (sink _ (ih ▸ step)).elim

def cone (L : List Ent) (t : Fn) [DecidableRel (Reaches L)] : List Ent :=
  L.filter fun e => Reaches L e.1 t

theorem cone_mem {L : List Ent} {t : Fn} {e : Ent} :
    e ∈ cone L t ↔ e ∈ L ∧ Reaches L e.1 t := by classical simp [cone]

theorem valid_filter {K : List Ent} (hv : Valid K) (P : Ent → Prop) [DecidablePred P]
    (h : ∀ e ∈ K, P e → ∀ d ∈ K, Reads e d.1 → P d) : Valid (K.filter P) := by
  induction K with
  | nil => trivial
  | cons e K ih =>
    have tail := ih hv.1 (fun d hd hp w hw => h d (List.mem_cons_of_mem _ hd) hp w
      (List.mem_cons_of_mem _ hw))
    by_cases hp : P e
    · rw [List.filter_cons_of_pos (by simpa using hp)]
      have op (u) (su : Src K u) (rd : Reads e u) : Src (K.filter P) u := by
        rcases su with ht | ⟨d,hd,rfl⟩
        · exact Or.inl ht
        · have hh := h e List.mem_cons_self hp d (List.mem_cons_of_mem _ hd) rd
          exact Or.inr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hh⟩,rfl⟩
      exact ⟨tail,hv.2.1,op _ hv.2.2.1 (Or.inl rfl),op _ hv.2.2.2 (Or.inr rfl)⟩
    · simpa [List.filter_cons,hp] using tail

theorem cone_valid {L : List Ent} (hv : Valid L) (t : Fn) : Valid (cone L t) := by
  classical
  apply valid_filter hv
  intro e he h d _ rd
  exact (Relation.ReflTransGen.single (show Link L d.1 e.1 from ⟨e,he,rd,rfl⟩)).trans h

theorem rank_bound (K : List Ent) (f : Fn) : rank K f ≤ K.length := by
  classical
  induction K with
  | nil => simp [rank]
  | cons e K ih => simp only [rank,List.length_cons]; split <;> omega

theorem rank_src {e : Ent} {K : List Ent} (hr : Red (e :: K)) {u : Fn} (su : Src K u) :
    rank (e :: K) u = rank K u := by
  classical
  have ne : e.1 ≠ u := fun h => red_new hr (h ▸ su)
  simp [rank,ne]

theorem link_rank {K : List Ent} (hr : Red K) {u v : Fn} (h : Link K u v) :
    rank K u < rank K v := by
  classical
  obtain ⟨d,hd,rd,rfl⟩ := h
  induction K with
  | nil => simp at hd
  | cons e K ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · have su : Src K u := rd.elim (fun h => h ▸ hr.1.2.2.1) (fun h => h ▸ hr.1.2.2.2)
      rw [rank_src hr su]
      simpa [rank] using Nat.lt_succ_of_le (rank_bound K u)
    · rw [rank_src hr (source_operand hr.1.1 hd rd),rank_src hr (Or.inr ⟨d,hd,rfl⟩)]
      exact ih (red_tail hr) hd

theorem reach_rank {L : List Ent} (hr : Red L) {u v : Fn} (h : Reaches L u v) :
    rank L u ≤ rank L v := by
  induction h with
  | refl => rfl
  | tail _ s ih => exact ih.trans (link_rank hr s).le

theorem reaches_input {L : List Ent} (hv : Valid L) {t : Fn} (st : Src L t)
    {a : ℕ} {y z : ℕ → Bool} (away : Away a y z) (diff : t y ≠ t z) :
    Reaches L (Proj a) t := by
  have prop (f : Fn) (h : Triv f) : f y = f z ∨ Reaches L (Proj a) f := by
    by_cases eq : f = Proj a
    · exact Or.inr (eq ▸ Relation.ReflTransGen.refl)
    · exact Or.inl (agree_triv away h eq)
  suffices H : ∀ K : List Ent, (∀ e ∈ K, e ∈ L) → Valid K →
      ∀ f, Src K f → f y = f z ∨ Reaches L (Proj a) f from
    (H L (fun _ => id) hv t st).resolve_left diff
  intro K
  induction K with
  | nil => intro _ _ f sf; exact prop f (sf.elim id (by simp))
  | cons e K ih =>
    intro sub vk f sf
    have tail := ih (fun d hd => sub d (List.mem_cons_of_mem _ hd)) vk.1
    rcases sf with ht | ⟨d,hd,rfl⟩
    · exact prop _ ht
    rcases List.mem_cons.mp hd with rfl | hd
    · have step {u : Fn} (rd : Reads d u) (h : Reaches L (Proj a) u) :
          Reaches L (Proj a) d.1 := h.tail ⟨d,sub d List.mem_cons_self,rd,rfl⟩
      rcases tail _ vk.2.2.1 with hl | hl
      swap
      · exact Or.inr (step (Or.inl rfl) hl)
      rcases tail _ vk.2.2.2 with hr | hr
      · exact Or.inl (by rw [vk.2.1]; exact congrArg₂ (bop _) hl hr)
      · exact Or.inr (step (Or.inr rfl) hr)
    · exact tail _ (Or.inr ⟨d,hd,rfl⟩)

theorem compare_outside {D : Finset Fn} {y z : ℕ → Bool}
    (base : ∀ f, Triv f → f ∉ D → f y = true → f z = true)
    (K : List Ent) (hv : Valid K)
    (gate : ∀ e ∈ K, e.1 ∉ D → (e.1 y = true → e.1 z = true) ∨
      (∀ u ∈ D, Reads e u → u y = true → u z = true)) :
    ∀ f, Src K f → f ∉ D → f y = true → f z = true := by
  induction K with
  | nil => intro f sf; exact base f (sf.elim id (by simp))
  | cons e K ih =>
    have tail := ih hv.1 (fun d hd => gate d (List.mem_cons_of_mem _ hd))
    intro f sf out
    rcases sf with ht | ⟨d,hd,rfl⟩
    · exact base _ ht out
    rcases List.mem_cons.mp hd with rfl | hd
    · rcases gate d List.mem_cons_self out with h | h
      · exact h
      · have op (u) (su : Src K u) (rd : Reads d u) : u y = true → u z = true := by
          by_cases hm : u ∈ D
          · exact h u hm rd
          · exact tail u su hm
        rw [hv.2.1]
        exact bop_mono _ _ _ _ _ (op _ hv.2.2.1 (Or.inl rfl)) (op _ hv.2.2.2 (Or.inr rfl))
    · exact tail _ (Or.inr ⟨d,hd,rfl⟩) out

def Frontier (K : List Ent) (D : Finset Fn) (u : Fn) :=
  ∀ e ∈ K, e.1 ∉ D → ∀ d ∈ D, Reads e d → d = u

def Barrier (K : List Ent) (D : Finset Fn) (w : Ent) :=
  ∀ e ∈ K, e.1 ∉ D → ∀ d ∈ D, Reads e d → e = w

def Side (a : ℕ) (D : Finset Fn) := Proj a ∈ D ∧ ∀ f ∈ D, f (pt a) = true

def Fork (K : List Ent) (a : ℕ) (u : Fn) :=
  ∃ D, Side a D ∧ u ∈ D ∧ Frontier K D u ∧
    ∃ d ∈ K, ∃ e ∈ K, d ≠ e ∧ Reads d u ∧ Reads e u

def Stop (K : List Ent) (a b : ℕ) (w : Ent) :=
  ∃ D, Side a D ∧ w.1 ∉ D ∧ Barrier K D w ∧ w ∈ K ∧ w.2.2.2 = true ∧
    w.1 (pt a) = false ∧ w.1 (pt b) = false ∧
    ∃ u v : Fn, Reads w u ∧ Reads w v ∧ u (pt a) = true ∧ v (pt b) = true ∧ u ≠ v

theorem pair_mono_left {g : Fn} (mg : Mono g) (a b : ℕ) :
    g (pt a) = true → g (pr a b) = true :=
  mg _ _ (fun _ h => decide_eq_true (Or.inl (of_decide_eq_true h)))

theorem pair_mono_right {g : Fn} (mg : Mono g) (a b : ℕ) :
    g (pt b) = true → g (pr a b) = true :=
  mg _ _ (fun _ h => decide_eq_true (Or.inr (of_decide_eq_true h)))

theorem pair_comm (a b : ℕ) : pr a b = pr b a := by funext i; simp [pr,or_comm]

theorem cone_walk {K : List Ent} {t : Fn} {a b : ℕ} (hv : Valid K) (st : Src K t)
    (offA : t (pt a) = false) (offB : t (pt b) = false) (on : t (pr a b) = true) :
    (∃ u, Fork K a u) ∨ ∃ w, Stop K a b w := by
  classical
  let rest (D : Finset Fn) := K.toFinset.filter fun e => e.1 ∉ D
  have go (k : ℕ) (D : Finset Fn) (u : Fn) (hk : (rest D).card = k)
      (sd : Side a D) (hu : u ∈ D) (front : Frontier K D u) :
      (∃ v, Fork K a v) ∨ ∃ w, Stop K a b w := by
    induction k using Nat.strong_induction_on generalizing D u with
    | ind k ih =>
      by_cases multi : ∃ d ∈ K, ∃ e ∈ K, d ≠ e ∧ Reads d u ∧ Reads e u
      · exact Or.inl ⟨u,D,sd,hu,front,multi⟩
      have out : t ∉ D := fun h => Bool.false_ne_true (offA.symm.trans (sd.2 _ h))
      let Next (e : Ent) := e.1 ∉ D ∧ Reads e u
      have ex : ∃ e ∈ K, Next e := by
        by_contra hn
        have hh := cut_agree hv sd.1 (pair_away a b) (by
          intro e he ho v hd rd
          exact (hn ⟨e,he,ho,front e he ho v hd rd ▸ rd⟩).elim) t st out
        rw [offB,on] at hh
        contradiction
      obtain ⟨A,w,B,eq,⟨outside,rd⟩,old⟩ := oldest Next K ex
      have hw : w ∈ K := by rw [eq]; simp
      have sub (d : Ent) (hd : d ∈ B) : d ∈ K := by
        rw [eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hd)
      have unique (e : Ent) (he : e ∈ K) (hr : Reads e u) : e = w := by
        by_contra ne
        exact multi ⟨e,he,w,hw,ne,hr,rd⟩
      have bar : Barrier K D w := fun e he ho v hd hr =>
        unique e he (front e he ho v hd hr ▸ hr)
      have different : w.1 (pt b) ≠ w.1 (pr a b) := by
        intro hs
        have hh := cut_agree hv sd.1 (pair_away a b)
          (fun e he ho v hd hr => bar e he ho v hd hr ▸ hs) t st out
        rw [offB,on] at hh
        contradiction
      cases warm : w.1 (pt a)
      case true =>
        let D' := insert w.1 D
        have lt : (rest D').card < k := by
          rw [← hk]
          apply Finset.card_lt_card
          apply (Finset.ssubset_iff_of_subset ?_).2
          · exact ⟨w,by simp [rest,hw,outside],by simp [rest,D']⟩
          · intro e he
            obtain ⟨hm,ho⟩ := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨hm,fun h => ho (Finset.mem_insert_of_mem h)⟩
        refine ih _ lt D' w.1 rfl ⟨Finset.mem_insert_of_mem sd.1,?_⟩
          (Finset.mem_insert_self _ _) ?_
        · intro v h
          rcases Finset.mem_insert.mp h with rfl | h
          · exact warm
          · exact sd.2 v h
        · intro e he ho v hd hr
          rcases Finset.mem_insert.mp hd with h | h
          · exact h
          · have eq := bar e he (fun hm => ho (Finset.mem_insert_of_mem hm)) v h hr
            exact (ho (eq ▸ Finset.mem_insert_self _ _)).elim
      case false =>
        have valid : Valid (A ++ w :: B) := eq ▸ hv
        obtain ⟨val,left,right⟩ := valid_mid A w B valid
        obtain ⟨g,sg,rg,op⟩ : ∃ g, Src B g ∧ Reads w g ∧
            w.1 = fun y => bop w.2.2.2 (u y) (g y) := by
          rcases rd with h | h
          · exact ⟨_,right,Or.inr rfl,by rw [val,h]⟩
          · exact ⟨_,left,Or.inl rfl,by rw [val,h]; funext y; exact bop_comm _ _ _⟩
        have hAnd : w.2.2.2 = true := by
          cases h : w.2.2.2
          · simp [op,h,bop,sd.2 u hu] at warm
          · rfl
        have ne : u ≠ g := by
          intro h
          simp [op,hAnd,bop,← h,sd.2 u hu] at warm
        have extg : g ∉ D := fun hm => ne (front w hw outside g hm rg).symm
        have same := cut_agree (valid_append A (w :: B) valid).1 sd.1 (pair_away a b)
          (fun e he ho v hd hh => (old e he ⟨ho,front e (sub e he) ho v hd hh ▸ hh⟩).elim)
          g sg extg
        have gb : g (pt b) = true := by
          cases h : g (pt b)
          · have h' := same.symm.trans h
            simp [op,hAnd,h,h',bop] at different
          · rfl
        have wb : w.1 (pt b) = false := by
          cases h : w.1 (pt b)
          · rfl
          · have on' := pair_mono_right (mono_ent hv hw) a b h
            exact (different (h.trans on'.symm)).elim
        exact Or.inr ⟨w,D,sd,outside,bar,hw,hAnd,warm,wb,u,g,rd,rg,sd.2 u hu,gb,ne⟩
  refine go _ {Proj a} (Proj a) rfl ⟨by simp,?_⟩ (by simp) ?_
  · intro f hf
    obtain rfl := Finset.mem_singleton.mp hf
    simp [pt]
  · intro _ _ _ _ hd _
    exact Finset.mem_singleton.mp hd

theorem fork_transfer {K : List Ent} {t u : Fn} {a b d : ℕ} (hv : Valid K) (st : Src K t)
    (off : t (pt a) = false) (on : t (pr a b) = true) (fork : Fork K a u)
    (hot : u (pt d) = true) : t (pr d b) = true := by
  obtain ⟨D,sd,_,front,w,hw,_,_,_,rd,_⟩ := fork
  have mu := src_mono hv (source_operand hv hw rd)
  have ext : t ∉ D := fun h => Bool.false_ne_true (off.symm.trans (sd.2 _ h))
  apply compare_outside (D := D) (y := pr a b) _ K hv _ t st ext on
  · intro f ht ho h
    rcases ht with ⟨c,rfl⟩ | ⟨i,rfl⟩
    · exact h
    · rcases of_decide_eq_true h with ha | hb
      · exact (ho (ha ▸ sd.1)).elim
      · exact decide_eq_true (Or.inr hb)
  · intro e he ho
    right
    intro v hd rd _
    rw [front e he ho v hd rd]
    exact pair_mono_left mu d b hot

theorem and_operands {K : List Ent} {e : Ent} (hv : Valid K) (he : e ∈ K)
    (op : e.2.2.2 = true) {u v : Fn} (ru : Reads e u) (rv : Reads e v) (ne : u ≠ v) :
    e.1 = fun y => u y && v y := by
  rw [ent_eq hv he,op]
  rcases ru with h | h <;> rcases rv with h' | h'
  · exact (ne (h.symm.trans h')).elim
  · rw [h,h']; rfl
  · rw [h,h']; funext y; exact Bool.and_comm _ _
  · exact (ne (h.symm.trans h')).elim

theorem stops_meet {K : List Ent} {a b : ℕ} {w z : Ent} (hv : Valid K)
    (sa : Stop K a b w) (sb : Stop K b a z) : w = z := by
  obtain ⟨_,_,_,_,hw,op,offA,offB,u,v,ru,rv,hotA,hotB,ne⟩ := sa
  obtain ⟨D,sd,_,bar,hz,_,offZ,_⟩ := sb
  have eq := and_operands hv hw op ru rv ne
  have cold : v (pt a) = false := by simpa [eq,hotA] using offA
  have vz : v (fun _ => false) = false := by
    cases hh : v (fun _ => false)
    · rfl
    · have := src_mono hv (source_operand hv hw rv) _ (pt a) (by simp) hh
      simp [cold] at this
  have zz : z.1 (fun _ => false) = false := by
    cases hh : z.1 (fun _ => false)
    · rfl
    · have := mono_ent hv hz _ (pt b) (by simp) hh
      simp [offZ] at this
  have inside : v ∈ D := by
    by_contra ho
    have away : Away b (fun _ => false) (pt b) := fun i h => by simp [pt,h]
    have hh := cut_agree hv sd.1 away
      (fun e he out f hd rd => bar e he out f hd rd ▸ zz.trans offZ.symm)
      v (source_operand hv hw rv) ho
    rw [vz,hotB] at hh
    contradiction
  exact bar w hw (fun h => Bool.false_ne_true (offB.symm.trans (sd.2 _ h))) v inside rv

theorem stops_safe {K : List Ent} {a b : ℕ} {w : Ent} {t : Fn} (hv : Valid K)
    (st : Src K t) (offA : t (pt a) = false) (offB : t (pt b) = false)
    (on : t (pr a b) = true) (sa : Stop K a b w) (sb : Stop K b a w) : Below w.1 t := by
  classical
  obtain ⟨A,sA,_,barA,_⟩ := sa
  obtain ⟨B,sB,_,barB,_⟩ := sb
  intro y hw
  have out : t ∉ A ∪ B := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Bool.false_ne_true (offA.symm.trans (sA.2 _ h))
    · exact Bool.false_ne_true (offB.symm.trans (sB.2 _ h))
  apply compare_outside (D := A ∪ B) (y := pr a b) _ K hv _ t st out on
  · intro f ht ho h
    rcases ht with ⟨c,rfl⟩ | ⟨i,rfl⟩
    · exact h
    · rcases of_decide_eq_true h with h | h
      · exact (ho (Finset.mem_union_left _ (h ▸ sA.1))).elim
      · exact (ho (Finset.mem_union_right _ (h ▸ sB.1))).elim
  · intro e he ho
    by_cases eq : e = w
    · exact Or.inl (fun _ => eq ▸ hw)
    right
    intro v hd rd _
    rcases Finset.mem_union.mp hd with h | h
    · exact (eq (barA e he (fun hm => ho (Finset.mem_union_left _ hm)) v h rd)).elim
    · exact (eq (barB e he (fun hm => ho (Finset.mem_union_right _ hm)) v h rd)).elim

def SplitPair (t : Fn) (a b : ℕ) (K : List Ent) :=
  ∃ w ∈ K, w.1 = t ∧ w.2.2.2 = true ∧
    ((w.2.1 (pt a) = true ∧ w.2.2.1 (pt b) = true) ∨
     (w.2.1 (pt b) = true ∧ w.2.2.1 (pt a) = true))

theorem term_cases {f : Fn} {s} {L : List Ent} {T} (hb : Bundle f L T)
    (bd : L.length + T.length ≤ s) (best : Best f s L) {t : Fn} (ht : t ∈ T)
    {a b : ℕ} (offA : t (pt a) = false) (offB : t (pt b) = false)
    (on : t (pr a b) = true) :
    (∃ u, Fork (cone L t) a u ∨ Fork (cone L t) b u) ∨ SplitPair t a b L := by
  let K := cone L t
  have hv : Valid K := cone_valid hb.1 t
  have st : Src K t := by
    rcases hb.2.1 _ ht with h | ⟨e,he,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨e,cone_mem.mpr ⟨he,Relation.ReflTransGen.refl⟩,rfl⟩
  rcases cone_walk hv st offA offB on with ⟨u,h⟩ | ⟨w,sw⟩
  · exact Or.inl ⟨u,Or.inl h⟩
  rcases cone_walk hv st offB offA (pair_comm a b ▸ on) with ⟨u,h⟩ | ⟨z,sz⟩
  · exact Or.inl ⟨u,Or.inr h⟩
  obtain rfl := stops_meet hv sw sz
  have safe := stops_safe hv st offA offB on sw sz
  obtain ⟨_,_,_,_,hw,op,_,_,u,v,ru,rv,hu,hv',ne⟩ := sw
  obtain ⟨hL,reach⟩ := cone_mem.mp hw
  have eq := sink_reach (fun _ => safe_sink hb bd best
    (fun y h => (hb.2.2 y).2 ⟨t,ht,safe y h⟩)) reach
  refine Or.inr ⟨_,hL,eq,op,?_⟩
  rcases ru with h | h <;> rcases rv with h' | h'
  · exact (ne (h.symm.trans h')).elim
  · exact Or.inl ⟨h ▸ hu,h' ▸ hv'⟩
  · exact Or.inr ⟨h' ▸ hv',h ▸ hu⟩
  · exact (ne (h.symm.trans h')).elim

theorem output_unique {L : List Ent} (hr : Red L) {e d : Ent}
    (he : e ∈ L) (hd : d ∈ L) (eq : e.1 = d.1) : e = d := by
  induction L with
  | nil => simp at he
  | cons w L ih =>
    rcases List.mem_cons.mp he with rfl | he'
    · rcases List.mem_cons.mp hd with rfl | hd'
      · rfl
      · exact (red_new hr (Or.inr ⟨d,hd',eq.symm⟩)).elim
    · rcases List.mem_cons.mp hd with rfl | hd'
      · exact (red_new hr (Or.inr ⟨e,he',eq⟩)).elim
      · exact ih (red_tail hr) he' hd'

def Credit (L : List Ent) (u : Fn) :=
  ∃ d ∈ L, ∃ e ∈ L, d ≠ e ∧ Reads d u ∧ Reads e u ∧
    ∃ t, Reaches L d.1 t ∧ Reaches L e.1 t

theorem fork_credit {L : List Ent} {t u : Fn} {a : ℕ}
    (h : Fork (cone L t) a u) : Credit L u := by
  obtain ⟨_,_,_,_,d,hd,e,he,ne,rd,re⟩ := h
  exact ⟨d,(cone_mem.mp hd).1,e,(cone_mem.mp he).1,ne,rd,re,t,
    (cone_mem.mp hd).2,(cone_mem.mp he).2⟩

def wires (L : List Ent) : List (Fn × Fn) :=
  L.flatMap fun e => [(e.2.1,e.1),(e.2.2.1,e.1)]

theorem wires_length (L : List Ent) : (wires L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons w L ih => simp [wires,List.flatMap_cons] at *; omega

theorem wire_mem {L : List Ent} {u v : Fn} : (u,v) ∈ wires L ↔ Link L u v := by
  simp only [wires,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  unfold Link Reads
  constructor
  · rintro ⟨e,he,h | h⟩
    · exact ⟨e,he,Or.inl h.1.symm,h.2.symm⟩
    · exact ⟨e,he,Or.inr h.1.symm,h.2.symm⟩
  · rintro ⟨e,he,h | h,eq⟩
    · exact ⟨e,he,Or.inl ⟨h.symm,eq.symm⟩⟩
    · exact ⟨e,he,Or.inr ⟨h.symm,eq.symm⟩⟩

theorem credit_finite (L : List Ent) :
    ∃ Q : Finset Fn, ∀ u, u ∈ Q ↔ Credit L u := by
  classical
  refine ⟨((wires L).map Prod.fst).toFinset.filter (Credit L),fun u => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨d,hd,e,he,_,rd,_⟩ := h
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u,d.1),wire_mem.mpr ⟨d,hd,rd,rfl⟩,rfl⟩)

theorem reach_color {α : Type} {L : List Ent} (col : Fn → α) {a b : Fn}
    (path : Reaches L a b)
    (step : ∀ u v, Reaches L a u → Link L u v → col u = col v) : col a = col b := by
  induction path with
  | refl => rfl
  | tail path edge ih => exact ih.trans (step _ _ path edge)

theorem drop_forks {L : List Ent} (hr : Red L) (Q : Finset Fn) (hq : ∀ u ∈ Q, Credit L u) :
    ∃ E : Finset (Fn × Fn), E.card + Q.card ≤ 2 * L.length ∧
      ∀ col : Fn → Fn, (∀ p ∈ E, col p.1 = col p.2) →
        ∀ u v, Link L u v → col u = col v := by
  classical
  let choose (u : Fn) := if h : Credit L u then h.choose.1 else u
  have spec (u : Fn) (hu : u ∈ Q) : Link L u (choose u) ∧
      ∃ v, v ≠ choose u ∧ Link L u v ∧ ∃ t, Reaches L (choose u) t ∧ Reaches L v t := by
    have h := hq u hu
    obtain ⟨hd,e,he,ne,rd,re,t,pd,pe⟩ := h.choose_spec
    simp only [choose,dite_eq_left h]
    exact ⟨⟨_,hd,rd,rfl⟩,e.1,fun eq => ne (output_unique hr he hd eq).symm,
      ⟨e,he,re,rfl⟩,t,pd,pe⟩
  let A := (wires L).toFinset
  let D := Q.image fun u => (u,choose u)
  let E := A \ D
  have sub : D ⊆ A := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr (wire_mem.mpr (spec u hu).1)
  have cardD : D.card = Q.card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  refine ⟨E,?_,?_⟩
  · have he := Finset.card_sdiff_add_card_eq_card sub
    have bd := List.toFinset_card_le (wires L)
    rw [wires_length] at bd
    change A.card ≤ 2 * L.length at bd
    change (A \ D).card + Q.card ≤ _
    omega
  · intro col same u v edge
    have go (k : ℕ) (u v : Fn) (hk : k = L.length - rank L u) (edge : Link L u v) :
        col u = col v := by
      induction k using Nat.strong_induction_on generalizing u v with
      | ind k ih =>
        have base {x} (hx : Link L u x) (keep : (u,x) ∉ D) : col u = col x :=
          same _ (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (wire_mem.mpr hx),keep⟩)
        by_cases hd : (u,v) ∈ D
        swap
        · exact base edge hd
        obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hd
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        obtain ⟨_,w,ne,ew,t,pv,pw⟩ := spec j hj
        have keep : (j,w) ∉ D := by
          rintro hm
          obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hm
          obtain ⟨rfl,eq'⟩ := Prod.mk.inj eq
          exact ne eq'.symm
        have later (x : Fn) (ex : Link L j x) (px : Reaches L x t) : col x = col t := by
          apply reach_color col px
          intro a b path ab
          have lt := (link_rank hr ex).trans_le (reach_rank hr path)
          have lb := rank_bound L a
          exact ih _ (by omega) a b rfl ab
        exact (base ew keep).trans ((later w ew pw).trans (later _ edge pv).symm)
    exact go _ u v rfl edge

theorem label_edges {α : Type} [DecidableEq α] (E : Finset (α × α)) (V : Finset α) :
    ∃ col : α → α, (∀ p ∈ E, col p.1 = col p.2) ∧ V.card ≤ (V.image col).card + E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨id,by simp,by simp⟩
  | @insert p E hp ih =>
    obtain ⟨col,same,bd⟩ := ih
    let merge (x : α) := if x = col p.1 then col p.2 else x
    let new (x : α) := merge (col x)
    have sub : V.image col ⊆ insert (col p.1) (V.image new) := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      by_cases h : col x = col p.1
      · simp [h]
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,hx,by simp [new,merge,h]⟩)
    have hle := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    refine ⟨new,?_,?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simp [new,merge]
      · exact congrArg merge (same q hq)
    · rw [Finset.card_insert_of_notMem hp]; omega

theorem fresh_bound {α : Type} [DecidableEq α] (F : List (α × α)) (fresh : FreshPairs F)
    (col : α → α) (same : ∀ p ∈ F, col p.1 = col p.2) (V : Finset α)
    (inside : ∀ p ∈ F, p.1 ∈ V ∧ p.2 ∈ V) :
    F.length + (V.image col).card ≤ V.card := by
  induction F generalizing V with
  | nil => simpa using (Finset.card_image_le (s := V) (f := col))
  | cons p F ih =>
    obtain ⟨ne,avoid,fresh⟩ := fresh
    have hp := inside p List.mem_cons_self
    have step := ih fresh (fun q hq => same q (List.mem_cons_of_mem _ hq)) (V.erase p.1) (by
      intro q hq
      obtain ⟨h₁,h₂⟩ := inside q (List.mem_cons_of_mem _ hq)
      exact ⟨Finset.mem_erase.mpr ⟨(avoid q hq).1,h₁⟩,Finset.mem_erase.mpr ⟨(avoid q hq).2,h₂⟩⟩)
    have sub : V.image col ⊆ (V.erase p.1).image col := by
      intro u hu
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      by_cases h : x = p.1
      · exact Finset.mem_image.mpr ⟨p.2,Finset.mem_erase.mpr ⟨ne.symm,hp.2⟩,
          (same p List.mem_cons_self).symm.trans (congrArg col h.symm)⟩
      · exact Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨h,hx⟩,rfl⟩
    have := Finset.card_le_card sub
    have := Finset.card_erase_add_one hp.1
    simp only [List.length_cons]
    omega

theorem compare_edges {α : Type} [DecidableEq α] (F : List (α × α)) (E : Finset (α × α))
    (fresh : FreshPairs F) (h : ∀ col : α → α, (∀ p ∈ E, col p.1 = col p.2) →
      ∀ p ∈ F, col p.1 = col p.2) : F.length ≤ E.card := by
  let V := (F.map Prod.fst).toFinset ∪ (F.map Prod.snd).toFinset
  obtain ⟨col,same,bd⟩ := label_edges E V
  have := fresh_bound F fresh col (h col same) V (fun p hp =>
    ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hp)),
     Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hp))⟩)
  omega

theorem fresh_map {α β : Type} (f : α → β) (inj : Function.Injective f)
    (F : List (α × α)) (hf : FreshPairs F) : FreshPairs (F.map fun p => (f p.1,f p.2)) := by
  induction F with
  | nil => trivial
  | cons p F ih =>
    refine ⟨fun h => hf.1 (inj h),?_,ih hf.2.2⟩
    intro q hq
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
    exact ⟨fun h => (hf.2.1 w hw).1 (inj h),fun h => (hf.2.1 w hw).2 (inj h)⟩

theorem gate_fresh (F : List (Fn × Fn)) (hf : FreshPairs F)
    (base : ∀ p ∈ F, Triv p.1 ∧ Triv p.2) (L : List Ent) (hr : Red L) :
    FreshPairs (L.map (fun e => (e.1,e.2.1)) ++ F) := by
  induction L with
  | nil => exact hf
  | cons e L ih =>
    have new := red_new hr
    refine ⟨fun h => new (h ▸ hr.1.2.2.1),?_,ih (red_tail hr)⟩
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      exact ⟨fun eq => new (Or.inr ⟨d,hd,eq⟩),fun eq => new
        (eq ▸ source_operand hr.1.1 hd (Or.inl rfl : Reads d d.2.1))⟩
    · exact ⟨fun eq => new (Or.inl (eq ▸ (base q h).1)),
        fun eq => new (Or.inl (eq ▸ (base q h).2))⟩

theorem term_source {L : List Ent} {t : Fn} (h : Src L t) : Src (cone L t) t := by
  rcases h with h | ⟨e,he,rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e,cone_mem.mpr ⟨he,Relation.ReflTransGen.refl⟩,rfl⟩

theorem fork_hot {L : List Ent} {a : ℕ} {u : Fn} (h : Fork L a u) : u (pt a) = true := by
  obtain ⟨_,sd,hu,_⟩ := h
  exact sd.2 _ hu

theorem cross_cycle {n} {G : SimpleGraph (Fin n)} (hf : Forest G) {a b x y : Fin n}
    (dis : Apart (a,b) (x,y)) (ab : G.Adj a b) (xy : G.Adj x y)
    (xb : G.Adj x b) (ay : G.Adj a y) : False :=
  noRing4 hf ab dis.2.2.2.symm xb.symm dis.1 xy dis.2.2.2 ay.symm dis.1.symm

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩

theorem gate_value {d : ℕ} (C : Circuit) (x : Fin d → Bool) (p : Nat) (g : Gate)
    (hp : C.gates[p]? = some g) :
    (C.wires (List.ofFn x)).getD (d + p) false =
      g.op.eval (g.inputs.map fun a =>
        if a < d + p then (C.wires (List.ofFn x)).getD a false else false) := by
  obtain ⟨pre, post, hgs, plen⟩ := split_at C.gates p g hp
  let w := wiresFrom pre (List.ofFn x)
  have wl : w.length = d + p := by simp [w, length_wiresFrom, plen]
  simp only [Circuit.wires, hgs, List.foldl_append, List.foldl_cons]
  change (wiresFrom post (w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))])).getD
        (d + p) false = _
  rw [getD_wiresFrom _ _ _ (by simp [wl])]
  have headValue : (w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]).getD (d + p) false =
      g.op.eval (g.inputs.map (fun i => w.getD i false)) := by rw [← wl]; simp
  rw [headValue]
  congr 1
  apply List.map_congr_left
  intro a ha
  by_cases h : a < d + p
  · simp only [h, ↓reduceIte]
    change w.getD a false = (wiresFrom post
           (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).getD a false
    rw [getD_wiresFrom post (w ++ [_]) a (by simp [wl]; omega)]
    rw [List.getD_append _ _ _ _ (by simpa [wl] using h)]
  · simp only [h, ↓reduceIte]
    rw [List.getD_eq_default _ _ (by omega)]

def W (C : Circuit) (d : ℕ) (p : ℕ) : Fn :=
  fun y => (C.wires (List.ofFn (fun i : Fin d => y i))).getD p false

theorem W_input (C : Circuit) (d p : ℕ) (hp : p < d) : W C d p = fun y => y p := by
  funext y
  show (wiresFrom C.gates (List.ofFn (fun i : Fin d => y i))).getD p false = y p
  rw [getD_wiresFrom _ _ _ (by simpa using hp)]
  simp [hp]

theorem W_big (C : Circuit) (d p : ℕ) (hp : d + C.gates.length ≤ p) : W C d p = fun _ => false := by
  funext y
  show (wiresFrom C.gates (List.ofFn (fun i : Fin d => y i))).getD p false = false
  rw [List.getD_eq_default]
  rw [length_wiresFrom]; simpa using hp

theorem gate_ent (C : Circuit) (hm : Monotone2 C) (d p : ℕ) (g : Gate)
    (hp : C.gates[p]? = some g) :
    ∃ (u v : Fn) (a : Bool), W C d (d + p) = (fun y => bop a (u y) (v y)) ∧
      (Triv u ∨ ∃ q < p, u = W C d (d + q)) ∧ (Triv v ∨ ∃ q < p, v = W C d (d + q)) := by
  have gv : ∀ y : ℕ → Bool, W C d (d + p) y =
      g.op.eval (g.inputs.map fun a => if a < d + p then W C d a y else false) :=
    fun y => gate_value C (fun i : Fin d => y i) p g hp
  have src : ∀ a : ℕ, Triv (fun y => if a < d + p then W C d a y else false) ∨
      ∃ q < p, (fun y => if a < d + p then W C d a y else false) = W C d (d + q) := by
    intro a
    by_cases h1 : a < d
    · left; right
      refine ⟨a, ?_⟩
      funext y
      have h2 : a < d + p := by omega
      simp only [h2, ↓reduceIte]
      rw [W_input C d a h1]
    · by_cases h2 : a < d + p
      · right
        refine ⟨a - d, by omega, ?_⟩
        funext y
        have e : d + (a - d) = a := by omega
        simp only [h2, ↓reduceIte, e]
      · left; left
        exact ⟨false, by funext y; simp only [h2, ↓reduceIte]⟩
  obtain ⟨hop, hlen⟩ := hm g (List.mem_of_getElem? hp)
  have hop' : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using hop
  rcases hi : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rcases hop' with ho | ho
    · exact ⟨fun _ => true, fun _ => true, true, by funext y; rw [gv y, hi, ho]; rfl,
        Or.inl (Or.inl ⟨true, rfl⟩), Or.inl (Or.inl ⟨true, rfl⟩)⟩
    · exact ⟨fun _ => false, fun _ => false, false, by funext y; rw [gv y, hi, ho]; rfl,
        Or.inl (Or.inl ⟨false, rfl⟩), Or.inl (Or.inl ⟨false, rfl⟩)⟩
  · refine ⟨_, _, true, ?_, src a, src a⟩
    funext y
    rw [gv y, hi]
    rcases hop' with ho | ho <;> rw [ho] <;> simp [GateOp.eval, bop]
  · rcases hop' with ho | ho
    · refine ⟨_, _, true, ?_, src a, src b⟩
      funext y
      rw [gv y, hi, ho]; simp [GateOp.eval, bop]
    · refine ⟨_, _, false, ?_, src a, src b⟩
      funext y
      rw [gv y, hi, ho]; simp [GateOp.eval, bop]
  · rw [hi] at hlen; simp at hlen

theorem prog (C : Circuit) (hm : Monotone2 C) (d : ℕ) : ∀ m : ℕ, m ≤ C.gates.length →
    ∃ L : List Ent, Valid L ∧ L.length = m ∧ ∀ q < m, ∃ e ∈ L, e.1 = W C d (d + q) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨[], trivial, rfl, by intro q hq; omega⟩
  | succ m ih =>
    intro hle
    obtain ⟨L, hV, hlen, hall⟩ := ih (by omega)
    have hlt : m < C.gates.length := by omega
    obtain ⟨u, v, a, hf, hu, hv⟩ := gate_ent C hm d m (C.gates[m]) (List.getElem?_eq_getElem hlt)
    have hsrc : ∀ w : Fn, (Triv w ∨ ∃ q < m, w = W C d (d + q)) → Src L w := by
      intro w hw
      rcases hw with ht | ⟨q, hq, rfl⟩
      · exact Or.inl ht
      · exact Or.inr (hall q hq)
    refine ⟨(W C d (d + m), u, v, a) :: L, ⟨hV, hf, hsrc u hu, hsrc v hv⟩, by simp [hlen], ?_⟩
    intro q hq
    by_cases hqm : q = m
    · subst hqm; exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨e, he, hee⟩ := hall q (by omega)
      exact ⟨e, List.mem_cons_of_mem _ he, hee⟩

theorem wire_mono (C : Circuit) (hm : Monotone2 C) (d p : ℕ) : Mono (W C d p) := by
  by_cases h1 : p < d
  · rw [W_input C d p h1]; exact triv_mono (Or.inr ⟨p, rfl⟩)
  by_cases h2 : d + C.gates.length ≤ p
  · rw [W_big C d p h2]; exact triv_mono (Or.inl ⟨false, rfl⟩)
  obtain ⟨L, hV, -, hall⟩ := prog C hm d C.gates.length (le_refl _)
  obtain ⟨e, he, hee⟩ := hall (p - d) (by omega)
  have e' : d + (p - d) = p := by omega
  rw [e'] at hee
  rw [← hee]
  exact chain Mono (fun a u v hu hv y y' hy h => bop_mono a _ _ _ _ (hu y y' hy) (hv y y' hy) h)
    L hV (fun e _ => Or.inr ⟨triv_mono, triv_mono⟩) e he

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

def V {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) : List Bool :=
  List.ofFn x ++ fs.map (fun f => f x)

def Sem {n : ℕ} (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) : Prop :=
  ∀ x : Fin n → Bool, wf gs (List.ofFn x) = V fs x

def Val {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (i : ℕ) (F : (Fin n → Bool) → Bool) : Prop :=
  i < n + fs.length ∧ ∀ x, (V fs x).getD i false = F x

theorem V_append {n : ℕ} (fs fs' : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) :
    V (fs ++ fs') x = V fs x ++ fs'.map (fun f => f x) := by
  simp [V]

theorem V_length {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) :
    (V fs x).length = n + fs.length := by simp [V]

theorem V_read {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) (j : ℕ)
    (hj : j < fs.length) : (V fs x).getD (n + j) false = fs.getD j (fun _ => false) x := by
  simp only [V]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, hj]

theorem val_ext {n : ℕ} {fs : List ((Fin n → Bool) → Bool)} {i : ℕ} {F : (Fin n → Bool) → Bool}
    (h : Val fs i F) (fs' : List ((Fin n → Bool) → Bool)) : Val (fs ++ fs') i F := by
  refine ⟨by have := h.1; simp; omega, fun x => ?_⟩
  rw [V_append, List.getD_append _ _ _ _ (by rw [V_length]; exact h.1)]
  exact h.2 x

theorem val_congr {n : ℕ} {fs : List ((Fin n → Bool) → Bool)} {i : ℕ}
    {F F' : (Fin n → Bool) → Bool} (h : Val fs i F) (e : ∀ x, F x = F' x) : Val fs i F' :=
  ⟨h.1, fun x => by rw [h.2 x, e x]⟩

theorem val_in {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (a : Fin n) :
    Val fs a.val (fun x => x a) := by
  refine ⟨by omega, fun x => ?_⟩
  simp only [V]
  rw [List.getD_append _ _ _ _ (by simp)]
  simp

theorem val_new {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (f : (Fin n → Bool) → Bool) :
    Val (fs ++ [f]) (n + fs.length) f := by
  refine ⟨by simp, fun x => ?_⟩
  rw [V_read _ _ _ (by simp)]
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

theorem sem_snoc {n : ℕ} {gs : List Gate} {fs : List ((Fin n → Bool) → Bool)} (h : Sem gs fs)
    (op : GateOp) (a b : ℕ) (A B : (Fin n → Bool) → Bool) (ha : Val fs a A) (hb : Val fs b B) :
    Sem (gs ++ [⟨op, [a, b]⟩]) (fs ++ [fun x => op.eval [A x, B x]]) := by
  intro x
  rw [wf_snoc, h x, V_append]
  simp only [List.map_cons, List.map_nil, ha.2 x, hb.2 x]

def StarMono (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

def St {n : ℕ} (G : SimpleGraph (Fin n)) (P : Fin n → Prop) (gs : List Gate)
    (fs : List ((Fin n → Bool) → Bool)) : Prop :=
  Sem gs fs ∧ fs.length = gs.length ∧ StarMono gs ∧
  (∀ j < gs.length, (gs.getD j ⟨GateOp.or, []⟩).op = GateOp.and →
    ∃ l, P l ∧ ∀ x, fs.getD j (fun _ => false) x = true → x l = true) ∧
  (∀ j < gs.length, (gs.getD j ⟨GateOp.or, []⟩).op = GateOp.and →
    ∃ c v : Fin n, G.Adj c v ∧
      fs.getD j (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = true ∧
      ∀ i < j, (gs.getD i ⟨GateOp.or, []⟩).op = GateOp.and →
        fs.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = false)

theorem st_nil {n : ℕ} (G : SimpleGraph (Fin n)) (P : Fin n → Prop) : St G P [] [] := by
  refine ⟨fun x => by simp [wf, V], rfl, by simp [StarMono], ?_, ?_⟩ <;> simp

theorem st_weak {n : ℕ} {G : SimpleGraph (Fin n)} {P Q : Fin n → Prop} {gs fs}
    (h : St G P gs fs) (hPQ : ∀ l, P l → Q l) : St G Q gs fs := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun j hj hand => ?_, h5⟩
  obtain ⟨l, hl, hl2⟩ := h4 j hj hand
  exact ⟨l, hPQ l hl, hl2⟩

theorem push {n : ℕ} {G : SimpleGraph (Fin n)} {P : Fin n → Prop} {gs : List Gate}
    {fs : List ((Fin n → Bool) → Bool)} (h : St G P gs fs) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) (a b : ℕ) (A B : (Fin n → Bool) → Bool)
    (ha : Val fs a A) (hb : Val fs b B)
    (nA : op = GateOp.and → ∃ l, P l ∧ ∀ x, op.eval [A x, B x] = true → x l = true)
    (nB : op = GateOp.and → ∃ c v : Fin n, G.Adj c v ∧
      op.eval [A (PEqualNP.EdgeOwnership.pairInput c v), B (PEqualNP.EdgeOwnership.pairInput c v)]
        = true ∧
      ∀ i < gs.length, (gs.getD i ⟨GateOp.or, []⟩).op = GateOp.and →
        fs.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = false) :
    St G P (gs ++ [⟨op, [a, b]⟩]) (fs ++ [fun x => op.eval [A x, B x]]) ∧
      Val (fs ++ [fun x => op.eval [A x, B x]]) (n + fs.length) (fun x => op.eval [A x, B x]) := by
  obtain ⟨hs, hl, hm, hA, hB⟩ := h
  refine ⟨⟨sem_snoc hs op a b A B ha hb, by simp [hl], ?_, ?_, ?_⟩, val_new _ _⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hm g hg
    · simp only [List.mem_singleton] at hg
      subst hg
      rcases hop with e | e <;> simp [e]
  · intro j hj hand
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [List.getD_append _ _ _ _ hj] at hand
      obtain ⟨l, hl1, hl2⟩ := hA j hj hand
      refine ⟨l, hl1, fun x hx => hl2 x ?_⟩
      rwa [List.getD_append _ _ _ _ (by omega)] at hx
    · subst hj
      rw [List.getD_append_right _ _ _ _ le_rfl] at hand
      simp only [Nat.sub_self, List.getD_cons_zero] at hand
      obtain ⟨l, hl1, hl2⟩ := nA hand
      refine ⟨l, hl1, fun x hx => hl2 x ?_⟩
      rw [← hl, List.getD_append_right _ _ _ _ le_rfl] at hx
      simpa using hx
  · intro j hj hand
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [List.getD_append _ _ _ _ hj] at hand
      obtain ⟨c, v, hadj, h1, h2⟩ := hB j hj hand
      refine ⟨c, v, hadj, ?_, fun i hi hand' => ?_⟩
      · rw [List.getD_append _ _ _ _ (by omega)]; exact h1
      · rw [List.getD_append _ _ _ _ (by omega)] at hand'
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h2 i hi hand'
    · subst hj
      rw [List.getD_append_right _ _ _ _ le_rfl] at hand
      simp only [Nat.sub_self, List.getD_cons_zero] at hand
      obtain ⟨c, v, hadj, h1, h2⟩ := nB hand
      refine ⟨c, v, hadj, ?_, fun i hi hand' => ?_⟩
      · rw [← hl, List.getD_append_right _ _ _ _ le_rfl]
        simpa using h1
      · rw [List.getD_append _ _ _ _ hi] at hand'
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h2 i hi hand'

theorem star_chain {n : ℕ} {G : SimpleGraph (Fin n)} {P : Fin n → Prop} :
    ∀ (rest : List (Fin n)) (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) (a : ℕ)
      (A : (Fin n → Bool) → Bool), St G P gs fs → Val fs a A →
      ∃ gs' fs' o, St G P gs' fs' ∧ (∃ fsn, fs' = fs ++ fsn) ∧
        gs'.length = gs.length + rest.length ∧
        Val fs' o (fun x => A x || rest.any (fun w => x w))
  | [], gs, fs, a, A, h, ha => ⟨gs, fs, a, h, ⟨[], by simp⟩, by simp, by simpa using ha⟩
  | w :: rest, gs, fs, a, A, h, ha => by
    obtain ⟨h1, h2⟩ := push h GateOp.or (Or.inr rfl) a w.val A (fun x => x w) ha (val_in fs w)
      (fun e => by simp at e) (fun e => by simp at e)
    obtain ⟨gs', fs', o, h3, ⟨fsn, hfs⟩, hlen, hv⟩ := star_chain rest _ _ _ _ h1 h2
    refine ⟨gs', fs', o, h3,
      ⟨(fun x => GateOp.or.eval [A x, x w]) :: fsn, by rw [hfs]; simp⟩,
    ?_, ?_⟩
    · rw [hlen]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    refine ⟨hv.1, fun x => ?_⟩
    rw [hv.2 x]
    simp [GateOp.eval, Bool.or_assoc]

def N {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) (c : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun w => G.Adj c w ∧ ¬ (w ∈ C ∧ w < c))

def gad {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) (c : Fin n)
    (x : Fin n → Bool) : Bool :=
  x c && decide (∃ w ∈ N G C c, x w = true)

theorem gad_empty {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    {c : Fin n} (h : N G C c = ∅) (x : Fin n → Bool) : gad G C c x = false := by
  simp [gad, h]

theorem gadget {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    {P : Fin n → Prop} (c : Fin n) (hP : ∀ l, P l → l ∈ C ∧ l < c) (hne : (N G C c).Nonempty)
    (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) (h : St G P gs fs) :
    ∃ gs' fs' o, St G (fun l => P l ∨ l = c) gs' fs' ∧ (∃ fsn, fs' = fs ++ fsn) ∧
      gs'.length = gs.length + (N G C c).card ∧ Val fs' o (gad G C c) := by
  have hL : (N G C c).toList ≠ [] := by
    rw [Ne, Finset.toList_eq_nil]; exact hne.ne_empty
  obtain ⟨w0, rest, hL⟩ := List.exists_cons_of_ne_nil hL
  have hw0 : w0 ∈ N G C c := by
    rw [← Finset.mem_toList, hL]; exact List.mem_cons_self
  have hcard : (N G C c).card = rest.length + 1 := by
    rw [← Finset.length_toList, hL]; simp
  have key : ∀ x : Fin n → Bool,
      (x w0 || rest.any (fun w => x w)) = decide (∃ w ∈ N G C c, x w = true) := by
    intro x
    have : (x w0 || rest.any (fun w => x w)) = (N G C c).toList.any (fun w => x w) := by
      rw [hL]; simp
    rw [this, Bool.eq_iff_iff]
    simp [List.any_eq_true, Finset.mem_toList]
  obtain ⟨gs1, fs1, o1, h1, ⟨fsn, hfs⟩, hlen1, hv1⟩ :=
    star_chain rest gs fs w0.val (fun x => x w0) h (val_in fs w0)
  have hlab := h1.2.2.2.1
  have hl1 := h1.2.1
  obtain ⟨h2, hv2⟩ := push (st_weak (Q := fun l => P l ∨ l = c) h1 (fun l hl => Or.inl hl))
    GateOp.and (Or.inl rfl) c.val o1
    (fun x => x c) _ (val_in fs1 c) hv1
    (fun _ => ⟨c, Or.inr rfl, fun x hx => by simp [GateOp.eval] at hx; exact hx.1⟩)
    (fun _ => ⟨c, w0, by
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw0; exact hw0.1, by
        simp [GateOp.eval, PEqualNP.EdgeOwnership.pairInput], by
        intro i hi hand
        obtain ⟨l, hl, hl2⟩ := hlab i hi hand
        obtain ⟨hlC, hlc⟩ := hP l hl
        cases hval : fs1.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c w0) with
        | false => rfl
        | true =>
          exfalso
          have := hl2 _ hval
          simp only [PEqualNP.EdgeOwnership.pairInput, decide_eq_true_eq] at this
          rcases this with rfl | rfl
          · exact lt_irrefl _ hlc
          · simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw0
            exact hw0.2 ⟨hlC, hlc⟩⟩)
  refine ⟨_, _, n + fs1.length, h2,
    ⟨fsn ++ [fun x => GateOp.and.eval [x c, x w0 || rest.any fun w => x w]], by rw [hfs]; simp⟩,
    ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, hlen1, hcard]; omega
  refine val_congr hv2 (fun x => ?_)
  simp only [GateOp.eval, gad, ← key x]
  simp

theorem build {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n))
    (S : Finset (Fin n)) : S ⊆ C →
    ∃ gs fs, St G (fun l => l ∈ S) gs fs ∧
      ((gs = [] ∧ ∀ c ∈ S, N G C c = ∅) ∨
       ∃ o, Val fs o (fun x => decide (∃ c ∈ S, gad G C c x = true)) ∧
         gs.length + 1 ≤ (∑ c ∈ S, (N G C c).card) + S.card) := by
  induction S using Finset.induction_on_max with
  | empty => intro _; exact ⟨[], [], st_nil G _, Or.inl ⟨rfl, by simp⟩⟩
  | insert c S hlt ih =>
    intro hsub
    have hcS : c ∉ S := fun hc => lt_irrefl _ (hlt c hc)
    obtain ⟨gs, fs, h, hcase⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
    have hP : ∀ l, l ∈ S → l ∈ C ∧ l < c :=
      fun l hl => ⟨hsub (Finset.mem_insert_of_mem hl), hlt l hl⟩
    by_cases hN : N G C c = ∅
    · refine ⟨gs, fs, st_weak h (fun l hl => Finset.mem_insert_of_mem hl), ?_⟩
      rcases hcase with ⟨hg, hall⟩ | ⟨o, hv, hlen⟩
      · left
        refine ⟨hg, ?_⟩
        intro c' hc'
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · exact hN
        · exact hall c' hc'
      · right
        refine ⟨o, val_congr hv ?_, ?_⟩
        · intro x
          simp [Finset.mem_insert, gad_empty hN]
        · rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]; omega
    · have hne : (N G C c).Nonempty := Finset.nonempty_iff_ne_empty.2 hN
      obtain ⟨gs1, fs1, o1, h1, ⟨fsn, hfs⟩, hlen1, hv1⟩ := gadget c hP hne gs fs h
      have h1' : St G (fun l => l ∈ insert c S) gs1 fs1 := by
        refine st_weak h1 ?_
        intro l hl
        rcases hl with hl | rfl
        · exact Finset.mem_insert_of_mem hl
        · exact Finset.mem_insert_self _ _
      rcases hcase with ⟨hg, hall⟩ | ⟨o, hv, hlen⟩
      · refine ⟨gs1, fs1, h1', Or.inr ⟨o1, val_congr hv1 ?_, ?_⟩⟩
        · intro x
          have : ¬ ∃ c' ∈ S, gad G C c' x = true := by
            rintro ⟨c', hc', hg'⟩
            rw [gad_empty (hall c' hc')] at hg'
            exact Bool.false_ne_true hg'
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Finset.mem_insert]
          constructor
          · intro hx; exact ⟨c, Or.inl rfl, hx⟩
          · rintro ⟨c', hc' | hc', hx⟩
            · subst hc'; exact hx
            · exact absurd ⟨c', hc', hx⟩ this
        · subst hg
          rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]
          simp at hlen1
          omega
      · obtain ⟨h2, hv2⟩ := push h1' GateOp.or (Or.inr rfl) o o1 _ _
          (by rw [hfs]; exact val_ext hv fsn) hv1 (fun e => by simp at e) (fun e => by simp at e)
        refine ⟨_, _, h2, Or.inr ⟨_, val_congr hv2 ?_, ?_⟩⟩
        · intro x
          rw [Bool.eq_iff_iff]
          simp only [GateOp.eval, List.any_cons, List.any_nil, Bool.or_false, id,
            Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
          constructor
          · rintro (⟨c', hc', hx⟩ | hx)
            · exact ⟨c', Or.inr hc', hx⟩
            · exact ⟨c, Or.inl rfl, hx⟩
          · rintro ⟨c', hc' | hc', hx⟩
            · subst hc'; exact Or.inr hx
            · exact Or.inl ⟨c', hc', hx⟩
        · rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]
          simp only [List.length_append, List.length_singleton]
          omega

theorem edge_N {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) {u v : Fin n} (h : G.Adj u v) :
    ∃ c ∈ C, ∃ w ∈ N G C c, (c = u ∧ w = v) ∨ (c = v ∧ w = u) := by
  simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hC u v h with hu | hv
  · by_cases hv' : v ∈ C ∧ v < u
    · refine ⟨v, hv'.1, u, ⟨h.symm, fun hh => lt_asymm hh.2 hv'.2⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨u, hu, v, ⟨h, hv'⟩, Or.inl ⟨rfl, rfl⟩⟩
  · by_cases hu' : u ∈ C ∧ u < v
    · exact ⟨u, hu'.1, v, ⟨h, fun hh => lt_asymm hh.2 hu'.2⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, hv, u, ⟨h.symm, hu'⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem any_gad {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) (x : Fin n → Bool) :
    decide (∃ c ∈ C, gad G C c x = true) = PEqualNP.MetaComplexity.NestedCover.graphFun G ∅ x := by
  rw [Bool.eq_iff_iff]
  simp only [PEqualNP.MetaComplexity.NestedCover.graphFun, gad, decide_eq_true_eq,
    Bool.and_eq_true, Bool.or_eq_true, Finset.notMem_empty, false_and, exists_false,
    false_or]
  constructor
  · rintro ⟨c, -, hc, w, hw, hxw⟩
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨c, w, hw.1, hc, hxw⟩
  · rintro ⟨u, v, h, hu, hv⟩
    obtain ⟨c, hc, w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := edge_N hC h
    · exact ⟨c, hc, hu, w, hw, hv⟩
    · exact ⟨c, hc, hv, w, hw, hu⟩

theorem sumN_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) :
    ∑ c ∈ C, (N G C c).card ≤ G.edgeSet.ncard := by
  rw [← Finset.card_sigma]
  have : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [this]
  apply Finset.card_le_card_of_injOn (fun p => s(p.1, p.2))
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, N, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hp.2.1
  · rintro ⟨c, w⟩ hp ⟨c', w'⟩ hq hpq
    simp only [Finset.mem_coe, Finset.mem_sigma, N, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp hq
    rcases Sym2.eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; rfl
    · exfalso
      subst h1; subst h2
      have e1 : ¬ w < c := fun hl => hp.2.2 ⟨hq.1, hl⟩
      have e2 : ¬ c < w := fun hl => hq.2.2 ⟨hp.1, hl⟩
      have : c = w := le_antisymm (not_lt.1 e1) (not_lt.1 e2)
      subst this
      exact G.irrefl hp.2.1

abbrev Signal (n : ℕ) := (Fin n → Bool) → Bool

def Budget {n : ℕ} (F : Signal n) (k : ℕ) : Prop :=
  (∀ x, F x = false) ∨ ∃ gs fs o, Sem gs fs ∧ StarMono gs ∧ Val fs o F ∧ gs.length + 1 ≤ k

abbrev graphValue {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Signal n :=
  NestedCover.graphFun G ∅

theorem graph_on {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool) :
    graphValue G x = true ↔ ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true := by
  simp [graphValue,NestedCover.graphFun]

theorem covered_budget {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Finset (Fin n))
    (hc : ∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) :
    Budget (graphValue G) (G.edgeFinset.card + T.card) := by
  obtain ⟨gs,fs,st,h⟩ := build G T T (subset_refl _)
  rcases h with ⟨_,he⟩ | ⟨o,hv,hl⟩
  · left
    intro x
    rw [show graphValue G x = _ from (any_gad hc x).symm]
    simp only [decide_eq_false_iff_not]
    rintro ⟨c,hc',hg⟩
    rw [gad_empty (he c hc')] at hg
    exact Bool.false_ne_true hg
  · right
    have bound := sumN_le G T
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at bound
    exact ⟨gs,fs,o,st.1,st.2.2.1,val_congr hv (any_gad hc),by omega⟩

theorem cover_upper {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Fin n)) (hT : ∀ a b, G.Adj a b → a ∈ T ∨ b ∈ T) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ G.edgeFinset.card + T.card - 1 ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide (G.Adj a b)) := by
  obtain ⟨C,hm,hs,he⟩ : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ G.edgeFinset.card + T.card - 1 ∧
      ∀ x, C.eval (List.ofFn x) = graphValue G x := by
    rcases covered_budget G T hT with hz | ⟨gs,fs,o,hsem,hm,hv,hl⟩
    · refine ⟨⟨[],n⟩,by simp [Monotone2],by simp [Circuit.size],fun x => ?_⟩
      rw [hz]
      show (List.ofFn x).getD n false = false
      exact List.getD_eq_default _ _ (by simp)
    · refine ⟨⟨gs,o⟩,hm,?_,fun x => ?_⟩
      · change gs.length ≤ _
        omega
      · show (wf gs (List.ofFn x)).getD o false = _
        rw [hsem,hv.2]
  refine ⟨C,hm,hs,?_,?_⟩
  · intro a
    rw [he]
    simp [graphValue,NestedCover.graphFun]
  · intro a b _
    rw [he,Bool.eq_iff_iff,graph_on]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨u,v,h,hu,hv⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (G.irrefl h).elim
      · exact h
      · exact h.symm
      · exact (G.irrefl h).elim
    · intro h
      exact ⟨a,b,h,Or.inl rfl,Or.inr rfl⟩

def rwGraph {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ a b, adj a b = adj b a)
    (hl : ∀ a, adj a a = false) : SimpleGraph (Fin n) where
  Adj := fun a b => adj a b = true
  symm := ⟨fun a b h => by rw [hs b a]; exact h⟩
  loopless := ⟨fun a h => by rw [hl a] at h; exact Bool.false_ne_true h⟩

theorem rwDecide {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ a b, adj a b = adj b a)
    (hl : ∀ a, adj a a = false) (a b : Fin n) [d : Decidable ((rwGraph adj hs hl).Adj a b)] :
    decide ((rwGraph adj hs hl).Adj a b) = adj a b := by
  have h : decide ((rwGraph adj hs hl).Adj a b) = decide (adj a b = true) :=
    decide_eq_decide.2 Iff.rfl
  rw [h, Bool.decide_eq_true]

theorem rwCard {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ a b, adj a b = adj b a)
    (hl : ∀ a, adj a a = false) [d : DecidableRel (rwGraph adj hs hl).Adj]
    [q : DecidablePred (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)] :
    (rwGraph adj hs hl).edgeFinset.card =
      (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card := by
  symm
  refine Finset.card_bij (fun e _ => Sym2.mk e.1 e.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    rw [Finset.mem_filter] at h
    rw [SimpleGraph.mem_edgeFinset]
    exact h.2.2
  · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
    rw [Finset.mem_filter] at h h'
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h.2.1 (not_lt_of_gt h'.2.1)
  · intro s
    refine Sym2.inductionOn s ?_
    intro a b h
    rw [SimpleGraph.mem_edgeFinset] at h
    have hab : adj a b = true := h
    rcases lt_trichotomy a b with l | rfl | l
    · exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hab⟩, rfl⟩
    · rw [hl] at hab
      exact absurd hab Bool.false_ne_true
    · exact ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, l, by rw [hs]; exact hab⟩, Sym2.eq_swap⟩

def pairPush (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def higher (k : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (k + ·)⟩

theorem after_push (pre w : List Bool) (gs : List Gate) :
    (gs.map (higher pre.length)).foldl pairPush (pre ++ w) = pre ++ gs.foldl pairPush w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g tail ih =>
    simp only [List.map_cons, List.foldl_cons]
    have h (i : ℕ) : (pre ++ w).getD (pre.length + i) false = w.getD i false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append]
    have eq : pairPush (pre ++ w) (higher pre.length g) = pre ++ pairPush w g := by
      simp only [pairPush, higher, List.map_map, Function.comp_def, h, List.append_assoc]
    rw [eq, ih]

def pairingEmb {n m : ℕ} (emb : Fin m → Fin n) (i : Fin m) : Gate :=
  ⟨GateOp.or, [(emb i).val, n + (emb i).val]⟩

theorem earlierEmb {n m : ℕ} (emb : Fin m → Fin n) (u v : Fin n)
    (l : List (Fin m)) (extra : List Bool) :
    (l.map (pairingEmb emb)).foldl pairPush (PEqualNP.Represents.oneEach u v ++ extra) =
      PEqualNP.Represents.oneEach u v ++
        (extra ++ l.map fun i => decide (emb i = u ∨ emb i = v)) := by
  induction l generalizing extra with
  | nil => simp
  | cons i rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    have val1 : (PEqualNP.Represents.oneEach u v ++ extra).getD (emb i).val false =
        decide (emb i = u) := by
      simp [PEqualNP.Represents.oneEach, List.getD_eq_getElem?_getD,
        List.getElem?_append, (emb i).isLt]
    have val2 : (PEqualNP.Represents.oneEach u v ++ extra).getD (n + (emb i).val) false =
        decide (emb i = v) := by
      simp [PEqualNP.Represents.oneEach, List.getD_eq_getElem?_getD,
        List.getElem?_append, (emb i).isLt]
    have eq : pairPush (PEqualNP.Represents.oneEach u v ++ extra) (pairingEmb emb i) =
        PEqualNP.Represents.oneEach u v ++ (extra ++ [decide (emb i = u ∨ emb i = v)]) := by
      simp only [pairPush, pairingEmb, List.map_cons, List.map_nil, GateOp.eval,
        List.any_cons, List.any_nil, id_eq, Bool.or_false, List.append_assoc, val1, val2]
      by_cases h1 : emb i = u <;> by_cases h2 : emb i = v <;> simp [h1, h2]
    rw [eq, ih]
    simp

def liftEmb {n m : ℕ} (emb : Fin m → Fin n) (C : Circuit) : Circuit :=
  ⟨(List.finRange m).map (pairingEmb emb) ++ C.gates.map (higher (n + n)), n + n + C.output⟩

theorem liftEmbEval {n m : ℕ} (emb : Fin m → Fin n) (C : Circuit) (u v : Fin n) :
    (liftEmb emb C).eval (PEqualNP.Represents.oneEach u v) =
      C.eval (List.ofFn fun i : Fin m => decide (emb i = u ∨ emb i = v)) := by
  have h := earlierEmb emb u v (List.finRange m) []
  simp only [List.append_nil, List.nil_append] at h
  have hl : (PEqualNP.Represents.oneEach u v).length = n + n := by
    simp [PEqualNP.Represents.oneEach]
  change (((List.finRange m).map (pairingEmb emb) ++
    C.gates.map (higher (n + n))).foldl pairPush (PEqualNP.Represents.oneEach u v)).getD
      (n + n + C.output) false = _
  rw [List.foldl_append, h, ← hl, after_push, ← List.ofFn_eq_map]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append, Circuit.eval, Circuit.wires]
  rfl

theorem liftEmbMono {n m : ℕ} (emb : Fin m → Fin n) (C : Circuit) (hc : Monotone2 C) :
    Monotone2 (liftEmb emb C) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    simp [pairingEmb]
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    simpa [higher] using hc q hq

theorem forest_double_upper (n : ℕ) (adj : Fin n → Fin n → Bool)
    (hs : ∀ a b, adj a b = adj b a) (hl : ∀ a, adj a a = false) (s : ℕ)
    (T : Finset (Fin n)) (hT : ∀ a b, adj a b = true → a ∈ T ∨ b ∈ T)
    (hbd : (Finset.univ.filter (fun a : Fin n => ∃ b, adj a b = true)).card +
      (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card +
      T.card ≤ s + 1) :
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => adj u v) s := by
  classical
  let M := Finset.univ.filter (fun a : Fin n => ∃ b, adj a b = true)
  by_cases hm : M.card = 0
  · refine ⟨⟨[], n + n⟩, by simp [Monotone2], by simp [Circuit.size], fun u v => ?_⟩
    have hfalse : adj u v = false := by
      cases h : adj u v
      · rfl
      · exfalso
        have hu : u ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, h⟩
        have hpos : 0 < M.card := Finset.card_pos.mpr ⟨u, hu⟩
        omega
    dsimp only
    rw [hfalse]
    change (PEqualNP.Represents.oneEach u v).getD (n + n) false = false
    exact List.getD_eq_default _ _ (by simp [PEqualNP.Represents.oneEach])
  · let m := M.card
    let eqv : Fin m ≃ M := (Fintype.equivFinOfCardEq (by simp [m])).symm
    let emb : Fin m → Fin n := fun i => (eqv i).val
    have hemb_inj : Function.Injective emb := fun i j h => eqv.injective (Subtype.ext h)
    have hemb_mem : ∀ i, emb i ∈ M := fun i => (eqv i).property
    let adj' : Fin m → Fin m → Bool := fun i j => adj (emb i) (emb j)
    let G' := rwGraph adj' (fun i j => hs (emb i) (emb j)) (fun i => hl (emb i))
    let T' : Finset (Fin m) := Finset.univ.filter (fun i => emb i ∈ T)
    have hT' : ∀ i j, G'.Adj i j → i ∈ T' ∨ j ∈ T' := by
      intro i j hij
      rcases hT (emb i) (emb j) hij with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hT'card : T'.card ≤ T.card := by
      apply Finset.card_le_card_of_injOn emb
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i _ j _ h; exact hemb_inj h
    have hEcard : G'.edgeFinset.card =
        (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card := by
      rw [← rwCard adj hs hl]
      refine Finset.card_bij (fun s _ => s.map emb) ?_ ?_ ?_
      · intro s hs'
        refine Sym2.inductionOn s ?_ hs'
        intro i j hij
        rw [SimpleGraph.mem_edgeFinset] at hij ⊢
        exact hij
      · intro s1 _ s2 _ h
        exact Sym2.map.injective hemb_inj h
      · intro s hs'
        refine Sym2.inductionOn s ?_ hs'
        intro u v huv
        rw [SimpleGraph.mem_edgeFinset] at huv
        have huM : u ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, huv⟩
        have hvM : v ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, by rw [hs]; exact huv⟩
        let i := eqv.symm ⟨u, huM⟩
        let j := eqv.symm ⟨v, hvM⟩
        have hi : emb i = u := congrArg Subtype.val (eqv.apply_symm_apply ⟨u, huM⟩)
        have hj : emb j = v := congrArg Subtype.val (eqv.apply_symm_apply ⟨v, hvM⟩)
        refine ⟨s(i, j), ?_, by simp [hi, hj]⟩
        rw [SimpleGraph.mem_edgeFinset]
        show adj (emb i) (emb j) = true
        rw [hi, hj]
        exact huv
    obtain ⟨C, hCm, hCs, hC1, hC2⟩ := cover_upper G' T' hT'
    have hC0 : C.eval (List.ofFn fun _ : Fin m => false) = false := by
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      let i0 : Fin m := ⟨0, hmpos⟩
      have hmono := wire_mono C hCm m C.output
      have hle : ∀ k, (fun _ => false) k = true → pt i0.val k = true := by intro k h; simp at h
      cases hz : C.eval (List.ofFn fun _ : Fin m => false)
      · rfl
      · exfalso
        have hw : W C m C.output (fun _ => false) = true := by
          simpa [W, Circuit.eval] using hz
        have h1' : W C m C.output (pt i0.val) = false := by
          simpa [W, pt, Circuit.eval, Fin.ext_iff] using hC1 i0
        have := hmono _ _ hle hw
        rw [h1'] at this
        exact Bool.false_ne_true this
    refine ⟨liftEmb emb C, liftEmbMono emb C hCm, ?_, fun u v => ?_⟩
    · have hsz : (liftEmb emb C).size = m + C.size := by
        simp [liftEmb, Circuit.size]
      have h1 : 1 ≤ G'.edgeFinset.card + T'.card := by
        have hmpos : 0 < m := Nat.pos_of_ne_zero hm
        obtain ⟨b, hb⟩ := (Finset.mem_filter.mp (hemb_mem ⟨0, hmpos⟩)).2
        have hbM : b ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, emb ⟨0, hmpos⟩, by rw [hs]; exact hb⟩
        let j := eqv.symm ⟨b, hbM⟩
        have hj : emb j = b := congrArg Subtype.val (eqv.apply_symm_apply ⟨b, hbM⟩)
        have hedge : s(⟨0, hmpos⟩, j) ∈ G'.edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset]
          show adj (emb ⟨0, hmpos⟩) (emb j) = true
          rw [hj]; exact hb
        have hpos := Finset.card_pos.mpr ⟨_, hedge⟩
        omega
      have hbd' : m + G'.edgeFinset.card + T.card ≤ s + 1 := by
        rw [hEcard]
        exact hbd
      omega
    · dsimp only
      rw [liftEmbEval]
      by_cases hu : u ∈ M
      · let i := eqv.symm ⟨u, hu⟩
        have hi : emb i = u := congrArg Subtype.val (eqv.apply_symm_apply ⟨u, hu⟩)
        by_cases hv : v ∈ M
        · let j := eqv.symm ⟨v, hv⟩
          have hj : emb j = v := congrArg Subtype.val (eqv.apply_symm_apply ⟨v, hv⟩)
          have hfn : (fun k : Fin m => decide (emb k = u ∨ emb k = v)) =
              (fun k : Fin m => decide (k = i ∨ k = j)) := by
            funext k; simp only [← hi, ← hj, hemb_inj.eq_iff]
          rw [hfn]
          by_cases hij : i = j
          · rw [hij]
            have hfn1 : (fun k : Fin m => decide (k = j ∨ k = j)) =
                (fun k : Fin m => decide (k = j)) := by funext k; simp
            rw [hfn1, hC1 j, ← hi, hij, hj, hl]
          · rw [hC2 i j hij, rwDecide]
            show adj (emb i) (emb j) = adj u v
            rw [hi, hj]
        · have hfn : (fun k : Fin m => decide (emb k = u ∨ emb k = v)) =
              (fun k : Fin m => decide (k = i)) := by
            funext k
            have hne : emb k ≠ v := fun h => hv (h ▸ hemb_mem k)
            simp only [hne, or_false, ← hi, hemb_inj.eq_iff]
          rw [hfn, hC1 i]
          cases h : adj u v
          · rfl
          · exact (hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, by rw [hs]; exact h⟩)).elim
      · by_cases hv : v ∈ M
        · let j := eqv.symm ⟨v, hv⟩
          have hj : emb j = v := congrArg Subtype.val (eqv.apply_symm_apply ⟨v, hv⟩)
          have hfn : (fun k : Fin m => decide (emb k = u ∨ emb k = v)) =
              (fun k : Fin m => decide (k = j)) := by
            funext k
            have hne : emb k ≠ u := fun h => hu (h ▸ hemb_mem k)
            simp only [hne, false_or, ← hj, hemb_inj.eq_iff]
          rw [hfn, hC1 j]
          cases h : adj u v
          · rfl
          · exact (hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, h⟩)).elim
        · have hfn : (fun k : Fin m => decide (emb k = u ∨ emb k = v)) =
              (fun _ : Fin m => false) := by
            funext k
            have hne1 : emb k ≠ u := fun h => hu (h ▸ hemb_mem k)
            have hne2 : emb k ≠ v := fun h => hv (h ▸ hemb_mem k)
            simp [hne1, hne2]
          rw [hfn, hC0]
          cases h : adj u v
          · rfl
          · exact (hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, h⟩)).elim

def BipPT {N : ℕ} (side : Fin N → Bool) (E : Fin N → Fin N → Prop) (f : Fn) : Prop :=
  Mono f ∧
  (∀ a : Fin N, f (pt a.val) = false) ∧
  (∀ a b : Fin N, side a ≠ side b → (f (pr a.val b.val) = true ↔ E a b))

theorem bip_bundle_term {N : ℕ} {side : Fin N → Bool} {G : SimpleGraph (Fin N)}
    {f : Fn} {L : List Ent} {T : List Fn}
    (hb : Bundle f L T) (ptf : BipPT side G.Adj f) {a b : Fin N}
    (hs : side a ≠ side b) (edge : G.Adj a b) :
    ∃ t ∈ T, t (pr a.val b.val) = true :=
  (hb.2.2 _).1 ((ptf.2.2 a b hs).2 edge)

theorem bip_term_off {N : ℕ} {side : Fin N → Bool} {G : SimpleGraph (Fin N)}
    {f : Fn} {L : List Ent} {T : List Fn}
    (hb : Bundle f L T) (ptf : BipPT side G.Adj f) {t : Fn} (ht : t ∈ T) (a : Fin N) :
    t (pt a.val) = false := by
  cases h : t (pt a.val)
  · rfl
  · have := (hb.2.2 _).2 ⟨t, ht, h⟩
    simp [ptf.2.1 a] at this

theorem bip_term_edge {N : ℕ} {side : Fin N → Bool} {G : SimpleGraph (Fin N)}
    {f : Fn} {L : List Ent} {T : List Fn}
    (hb : Bundle f L T) (ptf : BipPT side G.Adj f) {t : Fn} (ht : t ∈ T) {a b : Fin N}
    (hs : side a ≠ side b) (on : t (pr a.val b.val) = true) : G.Adj a b :=
  (ptf.2.2 a b hs).1 ((hb.2.2 _).2 ⟨t, ht, on⟩)

def BipCharge {N : ℕ} (L : List Ent) (T : List Fn) (p : Fin N × Fin N) :
    (Fn ⊕ Fn) × Bool → Prop
  | (.inl u, false) => ∃ t ∈ T, t (pr p.1.val p.2.val) = true ∧ Fork (cone L t) p.1.val u
  | (.inl u, true) => ∃ t ∈ T, t (pr p.1.val p.2.val) = true ∧ Fork (cone L t) p.2.val u
  | (.inr t, false) => t ∈ T ∧ ∃ w ∈ L, w.1 = t ∧ w.2.2.2 = true ∧
      w.2.1 (pt p.1.val) = true ∧ w.2.2.1 (pt p.2.val) = true
  | (.inr t, true) => t ∈ T ∧ ∃ w ∈ L, w.1 = t ∧ w.2.2.2 = true ∧
      w.2.1 (pt p.2.val) = true ∧ w.2.2.1 (pt p.1.val) = true

theorem bip_get_charge {N : ℕ} {side : Fin N → Bool} {G : SimpleGraph (Fin N)}
    {f : Fn} {L : List Ent} {T : List Fn} {s : ℕ}
    (hb : Bundle f L T) (bd : L.length + T.length ≤ s) (best : Best f s L)
    (ptf : BipPT side G.Adj f) (p : Fin N × Fin N)
    (h1 : side p.1 = false) (h2 : side p.2 = true) (adj : G.Adj p.1 p.2) :
    ∃ slot, BipCharge L T p slot := by
  have hne : side p.1 ≠ side p.2 := by rw [h1, h2]; decide
  obtain ⟨t, ht, on⟩ := bip_bundle_term hb ptf hne adj
  have walk := term_cases hb bd best ht (bip_term_off hb ptf ht p.1)
    (bip_term_off hb ptf ht p.2) on
  rcases walk with ⟨u, h | h⟩ | ⟨w, hw, eq, op, h | h⟩
  · exact ⟨(.inl u, false), t, ht, on, h⟩
  · exact ⟨(.inl u, true), t, ht, on, h⟩
  · exact ⟨(.inr t, false), ht, w, hw, eq, op, h⟩
  · exact ⟨(.inr t, true), ht, w, hw, eq, op, h⟩

theorem bip_different_charges {N : ℕ} {side : Fin N → Bool} {G : SimpleGraph (Fin N)}
    (hf : Forest G) {f : Fn} {L : List Ent} {T : List Fn} (hr : Red L)
    (hb : Bundle f L T) (ptf : BipPT side G.Adj f)
    {p q : Fin N × Fin N}
    (hp1 : side p.1 = false) (hp2 : side p.2 = true) (ep : G.Adj p.1 p.2)
    (hq1 : side q.1 = false) (hq2 : side q.2 = true) (eq' : G.Adj q.1 q.2)
    (dis : Apart p q) (slot : (Fn ⊕ Fn) × Bool)
    (hp : BipCharge L T p slot) (hq : BipCharge L T q slot) : False := by
  have hqp : side q.1 ≠ side p.2 := by rw [hq1, hp2]; decide
  have hpq : side p.1 ≠ side q.2 := by rw [hp1, hq2]; decide
  rcases slot with ⟨u | t, b⟩
  · cases b
    · obtain ⟨t, ht, onP, forkP⟩ := hp
      obtain ⟨r, hr', onQ, forkQ⟩ := hq
      apply cross_cycle hf dis ep eq'
      · exact bip_term_edge hb ptf ht hqp
          (fork_transfer (cone_valid hb.1 t) (term_source (hb.2.1 _ ht))
            (bip_term_off hb ptf ht p.1) onP forkP (fork_hot forkQ))
      · exact bip_term_edge hb ptf hr' hpq
          (fork_transfer (cone_valid hb.1 r) (term_source (hb.2.1 _ hr'))
            (bip_term_off hb ptf hr' q.1) onQ forkQ (fork_hot forkP))
    · obtain ⟨t, ht, onP, forkP⟩ := hp
      obtain ⟨r, hr', onQ, forkQ⟩ := hq
      apply cross_cycle hf dis ep eq'
      · exact (bip_term_edge hb ptf hr' (Ne.symm hqp)
          (fork_transfer (cone_valid hb.1 r) (term_source (hb.2.1 _ hr'))
            (bip_term_off hb ptf hr' q.2) (pair_comm _ _ ▸ onQ) forkQ (fork_hot forkP))).symm
      · exact (bip_term_edge hb ptf ht (Ne.symm hpq)
          (fork_transfer (cone_valid hb.1 t) (term_source (hb.2.1 _ ht))
            (bip_term_off hb ptf ht p.2) (pair_comm _ _ ▸ onP) forkP (fork_hot forkQ))).symm
  · cases b
    · obtain ⟨ht, w, hw, ew, op, ha, hb'⟩ := hp
      obtain ⟨_, z, hz, ez, _, hx, hy⟩ := hq
      obtain rfl := output_unique hr hw hz (ew.trans ez.symm)
      have left := src_mono hb.1 (source_operand hb.1 hw (Or.inl rfl : Reads w w.2.1))
      have right := src_mono hb.1 (source_operand hb.1 hw (Or.inr rfl : Reads w w.2.2.1))
      have cross (i j : Fin N) (hne : side i ≠ side j) (hi : w.2.1 (pt i.val) = true)
          (hj : w.2.2.1 (pt j.val) = true) : G.Adj i j := by
        apply bip_term_edge hb ptf ht hne
        rw [← ew, ent_eq hb.1 hw]
        simp [bop, op, pair_mono_left left i.val j.val hi, pair_mono_right right i.val j.val hj]
      exact cross_cycle hf dis ep eq' (cross q.1 p.2 hqp hx hb') (cross p.1 q.2 hpq ha hy)
    · obtain ⟨ht, w, hw, ew, op, hb', ha⟩ := hp
      obtain ⟨_, z, hz, ez, _, hy, hx⟩ := hq
      obtain rfl := output_unique hr hw hz (ew.trans ez.symm)
      have left := src_mono hb.1 (source_operand hb.1 hw (Or.inl rfl : Reads w w.2.1))
      have right := src_mono hb.1 (source_operand hb.1 hw (Or.inr rfl : Reads w w.2.2.1))
      have cross (i j : Fin N) (hne : side i ≠ side j) (hi : w.2.1 (pt i.val) = true)
          (hj : w.2.2.1 (pt j.val) = true) : G.Adj i j := by
        apply bip_term_edge hb ptf ht hne
        rw [← ew, ent_eq hb.1 hw]
        simp [bop, op, pair_mono_left left i.val j.val hi, pair_mono_right right i.val j.val hj]
      exact cross_cycle hf dis ep eq'
        (cross p.2 q.1 (Ne.symm hqp) hb' hx).symm (cross q.2 p.1 (Ne.symm hpq) hy ha).symm

theorem red_append {A B : List Ent} (hr : Red (A ++ B)) : Red B := by
  induction A with
  | nil => exact hr
  | cons a A ih => exact ih (red_tail hr)

theorem red_no_const {L : List Ent} (hr : Red L) :
    ∀ e ∈ L, ∀ c : Bool, e.2.1 ≠ (fun _ => c) ∧ e.2.2.1 ≠ (fun _ => c) := by
  intro e he c
  have hnt := hr.2.1 e he
  have hve := ent_eq hr.1 he
  obtain ⟨A, B, rfl⟩ := mem_split he
  have hredB : Red (e :: B) := red_append hr
  have hnew := red_new hredB
  have hsrc1 : Src B e.2.1 := hredB.1.2.2.1
  have hsrc2 : Src B e.2.2.1 := hredB.1.2.2.2
  constructor
  · intro h
    cases op : e.2.2.2 <;> cases c
    · have : e.1 = e.2.2.1 := by funext y; rw [hve]; simp [op, h, bop]
      exact hnew (this ▸ hsrc2)
    · have : e.1 = fun _ => true := by funext y; rw [hve]; simp [op, h, bop]
      exact hnt (Or.inl ⟨true, this⟩)
    · have : e.1 = fun _ => false := by funext y; rw [hve]; simp [op, h, bop]
      exact hnt (Or.inl ⟨false, this⟩)
    · have : e.1 = e.2.2.1 := by funext y; rw [hve]; simp [op, h, bop]
      exact hnew (this ▸ hsrc2)
  · intro h
    cases op : e.2.2.2 <;> cases c
    · have : e.1 = e.2.1 := by funext y; rw [hve]; simp [op, h, bop]
      exact hnew (this ▸ hsrc1)
    · have : e.1 = fun _ => true := by funext y; rw [hve]; simp [op, h, bop]
      exact hnt (Or.inl ⟨true, this⟩)
    · have : e.1 = fun _ => false := by funext y; rw [hve]; simp [op, h, bop]
      exact hnt (Or.inl ⟨false, this⟩)
    · have : e.1 = e.2.1 := by funext y; rw [hve]; simp [op, h, bop]
      exact hnew (this ▸ hsrc1)

theorem red_operands_ne {L : List Ent} (hr : Red L) :
    ∀ e ∈ L, e.2.1 ≠ e.2.2.1 := by
  intro e he heq
  obtain ⟨A, B, rfl⟩ := mem_split he
  have hredB : Red (e :: B) := red_append hr
  have h1 : e.1 = e.2.1 := by
    funext y
    rw [hredB.1.2.1, heq]
    cases e.2.2.2 <;> simp [bop]
  exact red_new hredB (h1 ▸ hredB.1.2.2.1)

def RelSrc {N : ℕ} (leaf : Fin N → Fn) (L : List Ent) (u : Fn) : Prop :=
  (∃ i : Fin N, leaf i = u) ∨ ∃ d ∈ L, d.1 = u

def RelValid {N : ℕ} (leaf : Fin N → Fn) : List Ent → Prop
  | [] => True
  | e :: L => RelValid leaf L ∧ e.1 = (fun y => bop e.2.2.2 (e.2.1 y) (e.2.2.1 y)) ∧
      RelSrc leaf L e.2.1 ∧ RelSrc leaf L e.2.2.1

theorem relValid_eval {N : ℕ} (leaf : Fin N → Fn) :
    ∀ L : List Ent, RelValid leaf L →
      ∃ (gs : List Gate) (idx : Fn → ℕ),
        gs.length = L.length ∧
        (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
        (∀ u, RelSrc leaf L u → idx u < N + gs.length) ∧
        (∀ (x : Fin N → Bool) (y : ℕ → Bool), (∀ i : Fin N, leaf i y = x i) →
          ∀ u, RelSrc leaf L u → (wiresFrom gs (List.ofFn x)).getD (idx u) false = u y) := by
  classical
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨[], fun u => if h : ∃ i : Fin N, leaf i = u then h.choose.val else 0,
      rfl, by simp, ?_, ?_⟩
    · intro u hu
      rcases hu with h | ⟨_, h, _⟩
      · simp [h, h.choose.isLt]
      · simp at h
    · intro x y hxy u hu
      rcases hu with h | ⟨_, h, _⟩
      · simp only [wiresFrom, List.foldl_nil, dite_eq_left h]
        rw [List.getD_eq_getElem _ _ (by simp [h.choose.isLt]), List.getElem_ofFn,
          ← hxy h.choose, h.choose_spec]
      · simp at h
  | cons e L ih =>
    intro hv
    obtain ⟨gs, idx, hlen, hmono, hlt, heval⟩ := ih hv.1
    let op : GateOp := if e.2.2.2 then GateOp.and else GateOp.or
    let g : Gate := ⟨op, [idx e.2.1, idx e.2.2.1]⟩
    let idx' : Fn → ℕ := fun u => if u = e.1 then N + gs.length else idx u
    refine ⟨gs ++ [g], idx', by simp [hlen], ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hmono q hq
      · obtain rfl := List.mem_singleton.mp hq
        refine ⟨?_, rfl⟩
        cases e.2.2.2 <;> simp [g, op]
    · intro u hu
      by_cases h : u = e.1
      · simp [idx', h]
      · simp only [idx', ite_eq_right h, List.length_append, List.length_singleton]
        have hu' : RelSrc leaf L u := by
          rcases hu with h1 | ⟨d, hd, rfl⟩
          · exact Or.inl h1
          · rcases List.mem_cons.mp hd with rfl | hd
            · exact (h rfl).elim
            · exact Or.inr ⟨d, hd, rfl⟩
        have := hlt u hu'
        omega
    · intro x y hxy u hu
      have hw : wiresFrom (gs ++ [g]) (List.ofFn x) =
          wiresFrom gs (List.ofFn x) ++
            [g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn x)).getD i false)] := by
        simp [wiresFrom, List.foldl_append]
      have hwl : (wiresFrom gs (List.ofFn x)).length = N + gs.length := by
        rw [length_wiresFrom, List.length_ofFn]
      rw [hw]
      by_cases h : u = e.1
      · subst h
        simp only [idx', ite_eq_left rfl]
        rw [List.getD_append_right _ _ _ _ (by omega), hwl, Nat.sub_self]
        simp only [List.getD_cons_zero, g, List.map_cons, List.map_nil]
        rw [heval x y hxy e.2.1 hv.2.2.1, heval x y hxy e.2.2.1 hv.2.2.2, hv.2.1]
        cases hbo : e.2.2.2 <;> simp [op, hbo, bop, GateOp.eval]
      · simp only [idx', ite_eq_right h]
        have hu' : RelSrc leaf L u := by
          rcases hu with h1 | ⟨d, hd, rfl⟩
          · exact Or.inl h1
          · rcases List.mem_cons.mp hd with rfl | hd
            · exact (h rfl).elim
            · exact Or.inr ⟨d, hd, rfl⟩
        have hlt' := hlt u hu'
        rw [List.getD_append _ _ _ _ (by omega)]
        exact heval x y hxy u hu'

theorem or_chain_circuit {N : ℕ} (base : List Gate) (idx : Fn → ℕ) :
    ∀ T : List Fn, T ≠ [] → (∀ t ∈ T, idx t < N + base.length) →
      ∃ (tail : List Gate) (out : ℕ),
        tail.length = T.length - 1 ∧
        (∀ g ∈ tail, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
        out < N + (base ++ tail).length ∧
        ∀ (x : Fin N → Bool),
          (wiresFrom (base ++ tail) (List.ofFn x)).getD out false =
            decide (∃ t ∈ T, (wiresFrom base (List.ofFn x)).getD (idx t) false = true) := by
  classical
  intro T
  induction T with
  | nil => intro h; exact (h rfl).elim
  | cons t ts ih =>
    intro _ hlt
    cases ts with
    | nil =>
      refine ⟨[], idx t, by simp, by simp, by simpa using hlt t List.mem_cons_self, fun x => ?_⟩
      simp
    | cons t2 ts' =>
      obtain ⟨tail, out, hlen, hgm, hout, hev⟩ := ih (by simp)
        (fun u hu => hlt u (List.mem_cons_of_mem _ hu))
      have htlt : idx t < N + base.length := hlt t List.mem_cons_self
      let g : Gate := ⟨GateOp.or, [idx t, out]⟩
      refine ⟨tail ++ [g], N + (base ++ tail).length, ?_, ?_, ?_, fun x => ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hgm q hq
        · obtain rfl := List.mem_singleton.mp hq
          exact ⟨Or.inr rfl, rfl⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · have hcat : base ++ (tail ++ [g]) = (base ++ tail) ++ [g] := (List.append_assoc _ _ _).symm
        rw [hcat]
        have hw : wiresFrom ((base ++ tail) ++ [g]) (List.ofFn x) =
            wiresFrom (base ++ tail) (List.ofFn x) ++
              [g.op.eval (g.inputs.map fun i => (wiresFrom (base ++ tail) (List.ofFn x)).getD i false)] := by
          simp [wiresFrom, List.foldl_append]
        have hwl : (wiresFrom (base ++ tail) (List.ofFn x)).length = N + (base ++ tail).length := by
          rw [length_wiresFrom, List.length_ofFn]
        rw [hw, List.getD_append_right _ _ _ _ (by omega), hwl, Nat.sub_self]
        simp only [List.getD_cons_zero, g, List.map_cons, List.map_nil, GateOp.eval,
          List.any_cons, List.any_nil, id_eq, Bool.or_false]
        have hpre : (wiresFrom (base ++ tail) (List.ofFn x)).getD (idx t) false =
            (wiresFrom base (List.ofFn x)).getD (idx t) false := by
          have h1 : wiresFrom (base ++ tail) (List.ofFn x) =
              wiresFrom tail (wiresFrom base (List.ofFn x)) := by
            simp [wiresFrom, List.foldl_append]
          rw [h1]
          exact getD_wiresFrom tail (wiresFrom base (List.ofFn x)) (idx t)
            (by rw [length_wiresFrom, List.length_ofFn]; exact htlt)
        rw [hpre, hev x]
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, exists_eq_or_imp]

theorem bundle_to_circuit {N : ℕ} (leaf : Fin N → Fn) (L : List Ent) (T : List Fn)
    (hv : RelValid leaf L) (hTne : T ≠ []) (hTsrc : ∀ t ∈ T, RelSrc leaf L t) :
    ∃ C : Circuit, Monotone2 C ∧ C.size = L.length + T.length - 1 ∧
      ∀ (x : Fin N → Bool) (y : ℕ → Bool), (∀ i : Fin N, leaf i y = x i) →
        C.eval (List.ofFn x) = decide (∃ t ∈ T, t y = true) := by
  classical
  obtain ⟨base, idx, hlen, hmono, hlt, heval⟩ := relValid_eval leaf L hv
  obtain ⟨tail, out, htlen, htmono, _, hev⟩ :=
    or_chain_circuit base idx T hTne (fun t ht => hlt t (hTsrc t ht))
  refine ⟨⟨base ++ tail, out⟩, ?_, ?_, fun x y hxy => ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · have hm := hmono g hg
      exact ⟨by rcases hm.1 with h | h <;> simp [h], by omega⟩
    · have hm := htmono g hg
      exact ⟨by rcases hm.1 with h | h <;> simp [h], by omega⟩
  · change (base ++ tail).length = L.length + T.length - 1
    have hTpos : 1 ≤ T.length := List.length_pos_iff.mpr hTne
    rw [List.length_append, hlen, htlen]
    omega
  · change (wiresFrom (base ++ tail) (List.ofFn x)).getD out false = _
    rw [hev x]
    congr 1
    exact propext (exists_congr fun t => and_congr_right fun ht => by
      rw [heval x y hxy t (hTsrc t ht)])

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  by_cases h1 : i < V.length
  · rw [ite_eq_right (by omega), List.getD_append _ _ _ _ h1]
  · by_cases h2 : i = V.length
    · subst h2
      rw [ite_eq_left rfl, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      rfl
    · rw [ite_eq_right h2, List.getD_eq_default _ _ (by simp; omega),
        List.getD_eq_default _ _ (by omega)]

theorem run_remap (φ : ℕ → ℕ) :
    ∀ (gs : List Gate) (W1 W2 : List Bool),
      (∀ k, k < gs.length → ∀ i, (φ i = W2.length + k ↔ i = W1.length + k)) →
      (∀ i, W1.getD i false = W2.getD (φ i) false) →
      ∀ i, (wiresFrom gs W1).getD i false =
        (wiresFrom (gs.map fun g => ({ op := g.op, inputs := g.inputs.map φ } : Gate)) W2).getD (φ i) false := by
  intro gs
  induction gs with
  | nil => intro W1 W2 _ h i; exact h i
  | cons g gs ih =>
    intro W1 W2 hφ h i
    simp only [wiresFrom, List.foldl_cons, List.map_cons]
    apply ih
    · intro k hk j
      have := hφ (k + 1) (by simp; omega) j
      simp only [List.length_append, List.length_singleton]
      constructor
      · intro hj; have := this.1 (by omega); omega
      · intro hj; have := this.2 (by omega); omega
    · intro j
      rw [getD_snoc, getD_snoc]
      have hb : g.op.eval (g.inputs.map fun r => W1.getD r false) =
          g.op.eval ((g.inputs.map φ).map fun r => W2.getD r false) := by
        rw [List.map_map]; congr 1; apply List.map_congr_left; intro r _; exact h r
      have h0 := hφ 0 (by simp) j
      simp only [Nat.add_zero] at h0
      by_cases hj : j = W1.length
      · rw [ite_eq_left hj, ite_eq_left (h0.2 hj)]; exact hb
      · rw [ite_eq_right hj, ite_eq_right (fun h' => hj (h0.1 h'))]; exact h j

theorem restrict_rep {n m s : ℕ} (A : Fin n → Fin n → Bool) (emb : Fin m → Fin n)
    (hinj : Function.Injective emb) (hrep : PEqualNP.Represents.RepSizeAtMost A s) :
    PEqualNP.Represents.RepSizeAtMost (fun i j : Fin m => A (emb i) (emb j)) s := by
  classical
  obtain ⟨C, hm, hsz, hev⟩ := hrep
  let ψ : ℕ → ℕ := fun i =>
    if hi : i < n then
      if h : ∃ k : Fin m, (emb k).val = i then h.choose.val else m + m + C.gates.length
    else if hi2 : i < n + n then
      if h : ∃ k : Fin m, n + (emb k).val = i then m + h.choose.val else m + m + C.gates.length
    else (m + m) + (i - (n + n))
  refine ⟨⟨C.gates.map fun g => ⟨g.op, g.inputs.map ψ⟩, ψ C.output⟩, ?_, ?_, fun u v => ?_⟩
  · intro g hg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
    simpa using hm q hq
  · simpa [Circuit.size] using hsz
  · dsimp only
    rw [← hev (emb u) (emb v)]
    change (wiresFrom (C.gates.map fun g => ⟨g.op, g.inputs.map ψ⟩)
      (PEqualNP.Represents.oneEach u v)).getD (ψ C.output) false =
      (wiresFrom C.gates (PEqualNP.Represents.oneEach (emb u) (emb v))).getD C.output false
    symm
    apply run_remap ψ C.gates (PEqualNP.Represents.oneEach (emb u) (emb v))
      (PEqualNP.Represents.oneEach u v)
    · intro k hk i
      simp only [PEqualNP.Represents.oneEach, List.length_append, List.length_ofFn, ψ]
      by_cases h1 : i < n
      · simp only [dite_eq_left h1]
        split_ifs with h
        · have := h.choose.isLt; constructor <;> omega
        · constructor <;> omega
      · by_cases h2 : i < n + n
        · simp only [dite_eq_right h1, dite_eq_left h2]
          split_ifs with h
          · have := h.choose.isLt; constructor <;> omega
          · constructor <;> omega
        · simp only [dite_eq_right h1, dite_eq_right h2]
          omega
    · intro i
      simp only [ψ]
      by_cases h1 : i < n
      · simp only [dite_eq_left h1]
        have hL : (PEqualNP.Represents.oneEach (emb u) (emb v)).getD i false =
            decide ((emb u).val = i) := by
          simp [PEqualNP.Represents.oneEach, List.getD_eq_getElem?_getD,
            List.getElem?_append, h1, Fin.ext_iff, eq_comm]
        rw [hL]
        split_ifs with h
        · have hR : (PEqualNP.Represents.oneEach u v).getD h.choose.val false =
              decide (h.choose = u) := by
            simp [PEqualNP.Represents.oneEach, List.getD_eq_getElem?_getD,
              List.getElem?_append, h.choose.isLt]
          rw [hR, decide_eq_decide]
          constructor
          · intro heq; exact hinj (Fin.ext (h.choose_spec.trans heq.symm))
          · intro heq; exact heq ▸ h.choose_spec
        · rw [List.getD_eq_default _ _ (by simp [PEqualNP.Represents.oneEach])]
          simp only [decide_eq_false_iff_not]
          intro heq; exact h ⟨u, heq⟩
      · by_cases h2 : i < n + n
        · simp only [dite_eq_right h1, dite_eq_left h2]
          have hL : (PEqualNP.Represents.oneEach (emb u) (emb v)).getD i false =
              decide (n + (emb v).val = i) := by
            simp [PEqualNP.Represents.oneEach, List.getD_eq_getElem?_getD,
              List.getElem?_append, h1, show i - n < n by omega, Fin.ext_iff]
            omega
          rw [hL]
          split_ifs with h
          · have hR : (PEqualNP.Represents.oneEach u v).getD (m + h.choose.val) false =
                decide (h.choose = v) := by
              simp [PEqualNP.Represents.oneEach, List.getD_eq_getElem?_getD, h.choose.isLt]
            rw [hR, decide_eq_decide]
            constructor
            · intro heq
              apply hinj
              apply Fin.ext
              have := h.choose_spec
              omega
            · intro heq
              have := h.choose_spec
              rw [heq] at this
              exact this
          · rw [List.getD_eq_default _ _ (by simp [PEqualNP.Represents.oneEach])]
            simp only [decide_eq_false_iff_not]
            intro heq; exact h ⟨v, heq⟩
        · simp only [dite_eq_right h1, dite_eq_right h2]
          rw [List.getD_eq_default _ _ (by simp [PEqualNP.Represents.oneEach]; omega),
            List.getD_eq_default _ _ (by simp [PEqualNP.Represents.oneEach])]

def sideDC (m : ℕ) (i : Fin (m + m)) : Bool := decide (m ≤ i.val)

def projDC (m : ℕ) (i : Fin (m + m)) : Fin m :=
  ⟨if i.val < m then i.val else i.val - m, by split_ifs <;> omega⟩

def doubleGraph {m : ℕ} (G : SimpleGraph (Fin m)) : SimpleGraph (Fin (m + m)) where
  Adj i j := sideDC m i ≠ sideDC m j ∧ G.Adj (projDC m i) (projDC m j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem doubleGraph_forest {m : ℕ} {G : SimpleGraph (Fin m)} (hf : Forest G) :
    Forest (doubleGraph G) := by
  classical
  intro S hS
  let P := S.image (projDC m)
  obtain ⟨v, hvP, hleaf⟩ := hf P (Finset.image_nonempty.mpr hS)
  obtain ⟨u, huS, huv⟩ := Finset.mem_image.mp hvP
  refine ⟨u, huS, fun a haS b hbS hua hub => ?_⟩
  have haP : projDC m a ∈ P := Finset.mem_image_of_mem _ haS
  have hbP : projDC m b ∈ P := Finset.mem_image_of_mem _ hbS
  have hpab : projDC m a = projDC m b := hleaf _ haP _ hbP (huv ▸ hua.2) (huv ▸ hub.2)
  have hsab : sideDC m a = sideDC m b := by
    have h1 := hua.1
    have h2 := hub.1
    cases hsa : sideDC m a <;> cases hsb : sideDC m b <;> cases hsu : sideDC m u <;> simp_all
  apply Fin.ext
  have hv := congrArg Fin.val hpab
  simp only [projDC, sideDC] at hv hsab
  by_cases ha : a.val < m <;> by_cases hb : b.val < m
  · simp [ha, hb] at hv; exact hv
  · exfalso; simp [show ¬ m ≤ a.val by omega, show m ≤ b.val by omega] at hsab
  · exfalso; simp [show m ≤ a.val by omega, show ¬ m ≤ b.val by omega] at hsab
  · simp [ha, hb] at hv; omega

theorem doubleGraph_edgeCard {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    [DecidableRel (doubleGraph G).Adj] :
    (doubleGraph G).edgeFinset.card = 2 * G.edgeFinset.card := by
  classical
  let leftEmb (i : Fin m) : Fin (m + m) := ⟨i.val, by omega⟩
  let rightEmb (i : Fin m) : Fin (m + m) := ⟨m + i.val, by omega⟩
  let f : Fin m × Fin m → Sym2 (Fin (m + m)) := fun p => s(leftEmb p.1, rightEmb p.2)
  let dirE : Finset (Fin m × Fin m) := Finset.univ.filter fun p => G.Adj p.1 p.2
  have h1 : (doubleGraph G).edgeFinset.card = dirE.card := by
    symm
    refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      have hab : G.Adj a b := (Finset.mem_filter.mp hp).2
      rw [SimpleGraph.mem_edgeFinset]
      refine ⟨?_, ?_⟩
      · simp [sideDC, leftEmb, rightEmb, a.isLt]
      · have hpa : projDC m (leftEmb a) = a := by apply Fin.ext; simp [projDC, leftEmb, a.isLt]
        have hpb : projDC m (rightEmb b) = b := by apply Fin.ext; simp [projDC, rightEmb]
        rw [hpa, hpb]; exact hab
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · have ha : a = c := Fin.ext (by simpa [leftEmb] using congrArg Fin.val h1')
        have hb : b = d := Fin.ext (by have := congrArg Fin.val h2'; simp [rightEmb] at this; omega)
        exact Prod.ext ha hb
      · exfalso
        have := congrArg Fin.val h1'
        simp [leftEmb, rightEmb] at this
        have := a.isLt; omega
    · intro s hs
      refine Sym2.inductionOn s ?_ hs
      intro x y hxy
      rw [SimpleGraph.mem_edgeFinset] at hxy
      by_cases hx : x.val < m
      · have hy : ¬ y.val < m := by
          have := hxy.1; simp [sideDC] at this; omega
        refine ⟨(projDC m x, projDC m y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.2⟩, ?_⟩
        have h1' : leftEmb (projDC m x) = x := by apply Fin.ext; simp [leftEmb, projDC, hx]
        have h2' : rightEmb (projDC m y) = y := by apply Fin.ext; simp [rightEmb, projDC, hy]; omega
        simp [f, h1', h2']
      · have hy : y.val < m := by
          have := hxy.1; simp [sideDC] at this; omega
        refine ⟨(projDC m y, projDC m x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.2.symm⟩, ?_⟩
        have h1' : leftEmb (projDC m y) = y := by apply Fin.ext; simp [leftEmb, projDC, hy]
        have h2' : rightEmb (projDC m x) = x := by apply Fin.ext; simp [rightEmb, projDC, hx]; omega
        simp [f, h1', h2', Sym2.eq_swap]
  have h2 : dirE.card = 2 * G.edgeFinset.card := by
    let up := dirE.filter fun p => p.1 < p.2
    let dn := dirE.filter fun p => p.2 < p.1
    have hunion : dirE = up ∪ dn := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, up, dn, Finset.mem_filter, dirE, Finset.mem_univ, true_and]
      constructor
      · intro h
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact (G.irrefl h).elim
        · exact Or.inr ⟨h, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint up dn := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      exact lt_asymm ‹a < b› ‹b < a›
    have hup : up.card = G.edgeFinset.card := by
      refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        rw [SimpleGraph.mem_edgeFinset]
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq heq
        have h1' := (Finset.mem_filter.mp hp).2
        have h2' := (Finset.mem_filter.mp hq).2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (lt_asymm h1' h2').elim
      · intro s hs
        refine Sym2.inductionOn s ?_ hs
        intro a b hab
        rw [SimpleGraph.mem_edgeFinset] at hab
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, hlt⟩, rfl⟩
        · exact (G.irrefl hab).elim
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩, hgt⟩, Sym2.eq_swap⟩
    have hdn : dn.card = up.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1').2.symm⟩, h2'⟩
      · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rfl
      · rintro ⟨a, b⟩ hp
        obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp hp
        exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1').2.symm⟩, h2'⟩, rfl⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hdn, hup]
    omega
  exact h1.trans h2

theorem oneEach_getD {m : ℕ} (u v : Fin m) (k : ℕ) :
    (PEqualNP.Represents.oneEach u v).getD k false =
      if k < m then decide (k = u.val)
      else if k < m + m then decide (k = m + v.val)
      else false := by
  unfold PEqualNP.Represents.oneEach
  by_cases h1 : k < m
  · rw [ite_eq_left h1, List.getD_append _ _ _ _ (by simp [h1]),
      List.getD_eq_getElem _ _ (by simp [h1]), List.getElem_ofFn]
    simp [Fin.ext_iff]
  · rw [ite_eq_right h1]
    by_cases h2 : k < m + m
    · rw [ite_eq_left h2, List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn,
        List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
      simp only [Fin.ext_iff, decide_eq_decide]
      omega
    · rw [ite_eq_right h2]
      exact List.getD_eq_default _ _ (by simp; omega)

theorem doubleGraph_rep_bipPT {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (C : Circuit) (hm : Monotone2 C)
    (hrep : ∀ u v : Fin m, C.eval (PEqualNP.Represents.oneEach u v) = decide (G.Adj u v)) :
    BipPT (sideDC m) (doubleGraph G).Adj (W C (m + m) C.output) := by
  refine ⟨wire_mono C hm _ _, ?_, ?_⟩
  · intro i
    have hmono := wire_mono C hm (m + m) C.output
    let u := projDC m i
    have hle : ∀ k, pt i.val k = true →
        (fun j => (PEqualNP.Represents.oneEach u u).getD j false) k = true := by
      intro k hk
      obtain rfl : k = i.val := of_decide_eq_true hk
      dsimp only
      rw [oneEach_getD]
      by_cases hi : i.val < m
      · have hu : u.val = i.val := by simp [u, projDC, hi]
        simp [hi, hu]
      · have hu : u.val = i.val - m := by simp [u, projDC, hi]
        have hi2 : i.val < m + m := i.isLt
        simp only [ite_eq_right hi, ite_eq_left hi2, decide_eq_true_eq]
        omega
    have hval : W C (m + m) C.output (fun j => (PEqualNP.Represents.oneEach u u).getD j false) = false := by
      have heq : (List.ofFn fun j : Fin (m + m) =>
          (PEqualNP.Represents.oneEach u u).getD j.val false) =
          PEqualNP.Represents.oneEach u u := by
        apply List.ext_getElem
        · simp [PEqualNP.Represents.oneEach]
        · intro j hj1 hj2
          simp only [List.getElem_ofFn, List.getD_eq_getElem _ _ hj2]
      change C.eval (List.ofFn _) = false
      rw [heq, hrep u u, decide_eq_false (G.irrefl (v := u))]
    cases h : W C (m + m) C.output (pt i.val)
    · rfl
    · have := hmono _ _ hle h
      rw [hval] at this
      exact (Bool.false_ne_true this).elim
  · intro a b hab
    have hside : (a.val < m ∧ m ≤ b.val) ∨ (m ≤ a.val ∧ b.val < m) := by
      simp only [sideDC, ne_eq, decide_eq_decide] at hab
      omega
    have heval (x y : Fin m) (hxy : ∀ j : Fin (m + m),
        pr a.val b.val j.val = (PEqualNP.Represents.oneEach x y).getD j.val false) :
        W C (m + m) C.output (pr a.val b.val) = decide (G.Adj x y) := by
      have heq : (List.ofFn fun j : Fin (m + m) => pr a.val b.val j.val) =
          PEqualNP.Represents.oneEach x y := by
        apply List.ext_getElem
        · simp [PEqualNP.Represents.oneEach]
        · intro j hj1 hj2
          simp only [List.getElem_ofFn]
          rw [hxy ⟨j, by simpa using hj1⟩, List.getD_eq_getElem _ _ hj2]
      change C.eval (List.ofFn _) = _
      rw [heq, hrep x y]
    rcases hside with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hpa : (projDC m a).val = a.val := by simp [projDC, ha]
      have hpb : (projDC m b).val = b.val - m := by simp [projDC, show ¬ b.val < m by omega]
      rw [heval (projDC m a) (projDC m b) (fun j => by
        rw [oneEach_getD]
        simp only [pr]
        by_cases hj : j.val < m
        · simp only [ite_eq_left hj, hpa, decide_eq_decide]; omega
        · simp only [ite_eq_right hj, ite_eq_left j.isLt, hpb, decide_eq_decide]; omega)]
      simp [doubleGraph, hab]
    · have hpa : (projDC m a).val = a.val - m := by simp [projDC, show ¬ a.val < m by omega]
      have hpb : (projDC m b).val = b.val := by simp [projDC, hb]
      rw [heval (projDC m b) (projDC m a) (fun j => by
        rw [oneEach_getD]
        simp only [pr]
        by_cases hj : j.val < m
        · simp only [ite_eq_left hj, hpb, decide_eq_decide]; omega
        · simp only [ite_eq_right hj, ite_eq_left j.isLt, hpa, decide_eq_decide]; omega)]
      simp [doubleGraph, hab, G.adj_comm]

abbrev GReach {N : ℕ} (G : SimpleGraph (Fin N)) : Fin N → Fin N → Prop :=
  Relation.ReflTransGen G.Adj

theorem GReach_symm {N : ℕ} {G : SimpleGraph (Fin N)} {a b : Fin N}
    (h : GReach G a b) : GReach G b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact (Relation.ReflTransGen.single step.symm).trans ih

theorem GReach_avoid_leaf {N : ℕ} {G G' : SimpleGraph (Fin N)} {v w : Fin N}
    (hvw_uniq : ∀ u, G.Adj v u → u = w)
    (hsub : ∀ a b, G.Adj a b → a ≠ v → b ≠ v → G'.Adj a b) :
    ∀ {a b : Fin N}, GReach G a b → a ≠ v → b ≠ v → GReach G' a b := by
  classical
  have of_reach : ∀ {a b : Fin N}, GReach G a b →
      ∃ n : ℕ, ∃ f : ℕ → Fin N, f 0 = a ∧ f n = b ∧ ∀ i < n, G.Adj (f i) (f (i + 1)) := by
    intro a b h
    induction h with
    | refl => exact ⟨0, fun _ => a, rfl, rfl, fun _ hi => by omega⟩
    | @tail b' c' _ step ih =>
      obtain ⟨n, f, h0, hn, hadj⟩ := ih
      refine ⟨n + 1, fun i => if i ≤ n then f i else c', by simp [h0], by simp, fun i hi => ?_⟩
      by_cases hlt : i < n
      · simp only [show i ≤ n by omega, ↓reduceIte, show i + 1 ≤ n by omega]
        exact hadj i hlt
      · have hieq : i = n := by omega
        rw [hieq]
        simp only [le_refl, ↓reduceIte, show ¬ (n + 1 ≤ n) by omega, hn]
        exact step
  have go : ∀ n : ℕ, ∀ (f : ℕ → Fin N),
      (∀ i < n, G.Adj (f i) (f (i + 1))) → f 0 ≠ v → f n ≠ v → GReach G' (f 0) (f n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro f hadj h0 hn
      by_cases hex : ∃ i, i < n ∧ f i = v
      · obtain ⟨i, hi, hfv⟩ := hex
        have hi0 : 0 < i := by
          by_contra h0i
          have : i = 0 := by omega
          exact h0 (this ▸ hfv)
        have hprev : f (i - 1) = w := hvw_uniq _ (by
          have := hadj (i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega, hfv] at this
          exact this.symm)
        have hnext : f (i + 1) = w := hvw_uniq _ (hfv ▸ hadj i hi)
        let g : ℕ → Fin N := fun j => if j ≤ i - 1 then f j else f (j + 2)
        have hgn : g (n - 2) = f n := by
          by_cases hle : n - 2 ≤ i - 1
          · have hni : i + 1 = n := by omega
            have hle' : n - 2 = i - 1 := by omega
            simp only [g, hle', le_refl, ↓reduceIte, hprev, ← hnext, hni]
          · simp only [g, ite_eq_right hle]
            rw [show n - 2 + 2 = n by omega]
        have hg0 : g 0 = f 0 := by simp [g]
        rw [← hg0, ← hgn]
        apply ih (n - 2) (by omega) g
        · intro j hj
          by_cases h1 : j + 1 ≤ i - 1
          · simp only [g, show j ≤ i - 1 by omega, ↓reduceIte, h1]
            exact hadj j (by omega)
          · by_cases h2 : j ≤ i - 1
            · have hjeq : j = i - 1 := by omega
              subst hjeq
              simp only [g, le_refl, ↓reduceIte, h1, hprev]
              rw [show i - 1 + 1 + 2 = i + 2 by omega, ← hnext]
              exact hadj (i + 1) (by omega)
            · simp only [g, h2, ↓reduceIte, show ¬ (j + 1 ≤ i - 1) by omega]
              rw [show j + 1 + 2 = j + 2 + 1 by omega]
              exact hadj (j + 2) (by omega)
        · rw [hg0]; exact h0
        · rw [hgn]; exact hn
      · have hno : ∀ i ≤ n, f i ≠ v := by
          intro i hi hfv
          by_cases hlt : i < n
          · exact hex ⟨i, hlt, hfv⟩
          · exact hn ((show i = n by omega) ▸ hfv)
        have hbuild : ∀ k ≤ n, GReach G' (f 0) (f k) := by
          intro k
          induction k with
          | zero => intro _; exact Relation.ReflTransGen.refl
          | succ k ihk =>
            intro hk
            exact (ihk (by omega)).tail
              (hsub _ _ (hadj k (by omega)) (hno k (by omega)) (hno (k + 1) hk))
        exact hbuild n le_rfl
  intro a b hab ha hb
  obtain ⟨n, f, h0, hn, hadj⟩ := of_reach hab
  subst h0; subst hn
  exact go n f hadj ha hb

def compFinset {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel (GReach G)] :
    Finset (Finset (Fin N)) :=
  Finset.univ.image (fun v : Fin N => Finset.univ.filter (GReach G v))

theorem forest_edge_comp_sum {N : ℕ} :
    ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel (GReach G)],
      Forest G → G.edgeFinset.card + (compFinset G).card = N := by
  classical
  have go : ∀ k : ℕ, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel (GReach G)],
      G.edgeFinset.card = k → Forest G → G.edgeFinset.card + (compFinset G).card = N := by
    intro k
    induction k with
    | zero =>
      intro G _ _ hk _
      have hno : ∀ a b : Fin N, ¬ G.Adj a b := by
        intro a b hab
        have : s(a, b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
        have hpos := Finset.card_pos.mpr ⟨_, this⟩
        omega
      have hreach : ∀ a b : Fin N, GReach G a b ↔ a = b := by
        intro a b
        constructor
        · intro h
          cases h using Relation.ReflTransGen.head_induction_on with
          | refl => rfl
          | head hab _ _ => exact (hno _ _ hab).elim
        · rintro rfl; exact Relation.ReflTransGen.refl
      have hcard : (compFinset G).card = N := by
        unfold compFinset
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab
          have hab' : Finset.univ.filter (GReach G a) = Finset.univ.filter (GReach G b) := hab
          have ha : a ∈ Finset.univ.filter (GReach G b) := by
            rw [← hab']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
          exact ((hreach b a).mp (Finset.mem_filter.mp ha).2).symm
      omega
    | succ k ih =>
      intro G _ _ hk hf
      let Vact : Finset (Fin N) := Finset.univ.filter fun a => ∃ b, G.Adj a b
      have hVne : Vact.Nonempty := by
        have hpos : 0 < G.edgeFinset.card := by omega
        obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
        refine Sym2.inductionOn s ?_ hs
        intro a b hab
        rw [SimpleGraph.mem_edgeFinset] at hab
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hab⟩⟩
      obtain ⟨v, hv, huniq⟩ := hf Vact hVne
      obtain ⟨w, hvw⟩ := (Finset.mem_filter.mp hv).2
      have hvw_uniq : ∀ u, G.Adj v u → u = w := by
        intro u hvu
        have hu : u ∈ Vact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvu.symm⟩
        have hw : w ∈ Vact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvw.symm⟩
        exact huniq u hu w hw hvu hvw
      let G' : SimpleGraph (Fin N) := {
        Adj := fun a b => G.Adj a b ∧ s(a, b) ≠ s(v, w)
        symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
        loopless := ⟨fun _ h => G.irrefl h.1⟩
      }
      have hf' : Forest G' := fun S hS => by
        obtain ⟨u, hu, hleaf⟩ := hf S hS
        exact ⟨u, hu, fun a ha b hb hua hub => hleaf a ha b hb hua.1 hub.1⟩
      have hedge' : G'.edgeFinset = G.edgeFinset.erase s(v, w) := by
        ext s
        refine Sym2.inductionOn s ?_
        intro a b
        simp only [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
        exact and_comm
      have hcard' : G'.edgeFinset.card = k := by
        rw [hedge', Finset.card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr hvw), hk]
        omega
      have hv_iso : ∀ u, ¬ G'.Adj v u := by
        intro u hu
        have := hvw_uniq u hu.1
        subst this
        exact hu.2 rfl
      have hreach_v : ∀ u, GReach G' v u ↔ u = v := by
        intro u
        constructor
        · intro h
          cases h using Relation.ReflTransGen.head_induction_on with
          | refl => rfl
          | head hvu _ _ => exact (hv_iso _ hvu).elim
        · rintro rfl; exact Relation.ReflTransGen.refl
      have hreach_ne : ∀ a b : Fin N, a ≠ v → b ≠ v → (GReach G' a b ↔ GReach G a b) := by
        intro a b ha hb
        constructor
        · intro h
          clear ha hb
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ s ih => exact ih.tail s.1
        · intro h
          exact GReach_avoid_leaf (G := G) (G' := G') hvw_uniq (fun x y hxy hxv hyv => ⟨hxy, fun heq => by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact hxv rfl
            · exact hyv rfl⟩) h ha hb
      let Cw := Finset.univ.filter (GReach G w)
      have hvw_ne : v ≠ w := fun h => G.irrefl (h ▸ hvw)
      have hC_eq : compFinset G' = insert ({v} : Finset (Fin N))
          (insert (Cw.erase v) ((compFinset G).erase Cw)) := by
        ext C
        simp only [compFinset, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨a, rfl⟩
          by_cases hav : a = v
          · left; subst hav
            ext u; simp [hreach_v]
          · by_cases haw : GReach G w a
            · right; left
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Cw]
              constructor
              · intro hua
                have huv : u ≠ v := fun h => by
                  subst h; exact hav ((hreach_v a).mp (GReach_symm hua))
                exact ⟨huv, haw.trans ((hreach_ne a u hav huv).mp hua)⟩
              · rintro ⟨huv, hwu⟩
                exact (hreach_ne a u hav huv).mpr ((GReach_symm haw).trans hwu)
            · right; right
              refine ⟨?_, a, ?_⟩
              · intro heq
                have haC : a ∈ Cw := by
                  rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
                exact haw (Finset.mem_filter.mp haC).2
              · ext u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hau
                  have huv : u ≠ v := fun h => by
                    subst h
                    have hwa : GReach G w a := (Relation.ReflTransGen.single hvw.symm).trans (GReach_symm hau)
                    exact haw hwa
                  exact (hreach_ne a u hav huv).mpr hau
                · intro hau
                  have huv : u ≠ v := fun h => by
                    subst h; exact hav ((hreach_v a).mp (GReach_symm hau))
                  exact (hreach_ne a u hav huv).mp hau
        · rintro (rfl | rfl | ⟨hne, a, rfl⟩)
          · refine ⟨v, ?_⟩; ext u; simp [hreach_v]
          · refine ⟨w, ?_⟩
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Cw]
            constructor
            · intro hwu
              have huv : u ≠ v := fun h => by subst h; exact hvw_ne ((hreach_v w).mp (GReach_symm hwu)).symm
              exact ⟨huv, (hreach_ne w u hvw_ne.symm huv).mp hwu⟩
            · rintro ⟨huv, hwu⟩
              exact (hreach_ne w u hvw_ne.symm huv).mpr hwu
          · have hnotw : ¬ GReach G w a := by
              intro hwa
              apply hne
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Cw]
              exact ⟨fun hau => hwa.trans hau, fun hwu => (GReach_symm hwa).trans hwu⟩
            have hav : a ≠ v := fun h => by subst h; exact hnotw (Relation.ReflTransGen.single hvw.symm)
            refine ⟨a, ?_⟩
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hau
              have huv : u ≠ v := fun h => by subst h; exact hav ((hreach_v a).mp (GReach_symm hau))
              exact (hreach_ne a u hav huv).mp hau
            · intro hau
              have huv : u ≠ v := fun h => by
                subst h
                exact hnotw ((Relation.ReflTransGen.single hvw.symm).trans (GReach_symm hau))
              exact (hreach_ne a u hav huv).mpr hau
      have hCw_mem : Cw ∈ compFinset G := Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
      have h1 : ({v} : Finset (Fin N)) ≠ Cw.erase v := by
        intro h
        have hv1 : v ∈ Cw.erase v := by rw [← h]; simp
        exact (Finset.mem_erase.mp hv1).1 rfl
      have h2 : ({v} : Finset (Fin N)) ∉ (compFinset G).erase Cw := by
        intro h
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
        have hva : v ∈ Finset.univ.filter (GReach G a) := by rw [ha]; simp
        have hwa : GReach G a w := (Finset.mem_filter.mp hva).2.trans (Relation.ReflTransGen.single hvw)
        have hwm : w ∈ ({v} : Finset (Fin N)) := by
          rw [← ha]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa⟩
        exact hvw_ne (Finset.mem_singleton.mp hwm).symm
      have h3 : Cw.erase v ∉ (compFinset G).erase Cw := by
        intro h
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
        have hwa : w ∈ Finset.univ.filter (GReach G a) := by
          rw [ha]; exact Finset.mem_erase.mpr ⟨hvw_ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
        have hva : v ∈ Finset.univ.filter (GReach G a) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hwa).2.trans (Relation.ReflTransGen.single hvw.symm)⟩
        rw [ha] at hva
        exact (Finset.mem_erase.mp hva).1 rfl
      have hcomp' : (compFinset G').card = (compFinset G).card + 1 := by
        rw [hC_eq, Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem h3, Finset.card_erase_of_mem hCw_mem]
        have hpos := Finset.card_pos.mpr ⟨Cw, hCw_mem⟩
        omega
      have hih := ih G' hcard' hf'
      omega
  intro G _ _ hf
  exact go G.edgeFinset.card G rfl hf

theorem tree_edgeCard {N : ℕ} (K : SimpleGraph (Fin N)) [DecidableRel K.Adj]
    (hf : Forest K) (hN : 1 ≤ N) (hconn : ∀ u v : Fin N, GReach K u v) :
    K.edgeFinset.card + 1 = N := by
  classical
  have hsum := forest_edge_comp_sum K hf
  have hc : (compFinset K).card = 1 := by
    have heq : compFinset K = {Finset.univ} := by
      ext C
      simp only [compFinset, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨v, rfl⟩
        ext u; simp [hconn v u]
      · rintro rfl
        refine ⟨⟨0, by omega⟩, ?_⟩
        ext u; simp [hconn ⟨0, by omega⟩ u]
    rw [heq]; simp
  omega

theorem no_unused_proj {N s : ℕ} {f : Fn} {L : List Ent} {T : List Fn}
    (hb : Bundle f L T) (bd : L.length + T.length ≤ s) (best : Best f s L)
    (hdep : ∀ y z : ℕ → Bool, (∀ k < N, y k = z k) → f y = f z)
    {e : Ent} (he : e ∈ L) {i : ℕ} (hi : N ≤ i) : ¬ Reads e (Proj i) := by
  classical
  intro hread
  obtain ⟨M, hm, _, _, strict, spec⟩ :=
    mask_down (Proj i) [] (Or.inl (Or.inr ⟨i, rfl⟩)) L (by simpa using hb.1)
  have hlt : M.length < L.length := by
    have := strict ⟨e, he, hread⟩
    simpa using this
  let g (t : Fn) := if h : Src L t then (spec t (by simpa using h)).choose else Zero
  have gspec (t : Fn) (ht : t ∈ T) : Src M (g t) ∧ Masked (Proj i) t (g t) := by
    have hs := hb.2.1 t ht
    simpa [g, hs] using (spec t (by simpa using hs)).choose_spec
  let U := T.map g
  have hU : Bundle f M U := by
    refine ⟨hm, ?_, ?_⟩
    · intro u hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      exact (gspec t ht).1
    · intro y
      constructor
      · intro hf
        let y' : ℕ → Bool := fun k => if k = i then false else y k
        have hfy' : f y' = true := by
          rw [← hdep y y' (fun k hk => by simp [y', show k ≠ i by omega])]
          exact hf
        obtain ⟨t, ht, hty'⟩ := (hb.2.2 y').1 hfy'
        have hg_y' : g t y' = true := by
          have := (gspec t ht).2.2.1 y' (by simp [Proj, y'])
          rw [this]; exact hty'
        have hmg : Mono (g t) := src_mono hm (gspec t ht).1
        have hle : ∀ k, y' k = true → y k = true := by
          intro k hk
          by_cases hki : k = i
          · simp [y', hki] at hk
          · simpa [y', hki] using hk
        exact ⟨g t, List.mem_map_of_mem ht, hmg y' y hle hg_y'⟩
      · rintro ⟨u, hu, huy⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
        exact (hb.2.2 y).2 ⟨t, ht, (gspec t ht).2.1 y huy⟩
  have hbest := best M U hU (by simp only [U, List.length_map]; omega)
  omega

theorem wire_dep (C : Circuit) (N p : ℕ) (y z : ℕ → Bool)
    (h : ∀ k < N, y k = z k) : W C N p y = W C N p z := by
  have heq : (List.ofFn fun i : Fin N => y i.val) = (List.ofFn fun i : Fin N => z i.val) := by
    congr 1; funext i; exact h i.val i.isLt
  simp only [W, heq]

def WireComp (L : List Ent) : Fn → Fn → Prop :=
  Relation.EqvGen (Link L)

theorem wireComp_of_reaches {L : List Ent} {u v : Fn} (h : Reaches L u v) : WireComp L u v := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ s ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ s)

theorem wireComp_color {α : Type} {L : List Ent} (col : Fn → α)
    (hlink : ∀ u v, Link L u v → col u = col v) {u v : Fn} (h : WireComp L u v) :
    col u = col v := by
  induction h with
  | rel _ _ r => exact hlink _ _ r
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem valid_wireComp_filter {L : List Ent} (hv : Valid L) (r : Fn)
    [DecidablePred (fun e : Ent => WireComp L e.1 r)] :
    Valid (L.filter fun e => WireComp L e.1 r) := by
  apply valid_filter hv
  intro e he h d _ rd
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨e, he, rd, rfl⟩) h

theorem red_wireComp_filter {L : List Ent} (hr : Red L) (r : Fn)
    [DecidablePred (fun e : Ent => WireComp L e.1 r)] :
    Red (L.filter fun e => WireComp L e.1 r) := by
  refine ⟨valid_wireComp_filter hr.1 r, fun e he => hr.2.1 e (List.mem_of_mem_filter he), ?_⟩
  have hsub : (L.filter fun e => WireComp L e.1 r).Sublist L := List.filter_sublist
  exact hr.2.2.sublist (hsub.map Prod.fst)

theorem star_fresh {α : Type} (r : α) :
    ∀ (xs : List α), xs.Nodup → r ∉ xs → FreshPairs (xs.map fun x => (x, r)) := by
  intro xs
  induction xs with
  | nil => intro _ _; trivial
  | cons x xs ih =>
    intro hnd hr
    obtain ⟨hx_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hxr : x ≠ r := fun h => hr (h ▸ List.mem_cons_self)
    have hr' : r ∉ xs := fun h => hr (List.mem_cons_of_mem _ h)
    refine ⟨hxr, ?_, ih hnd' hr'⟩
    intro q hq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    exact ⟨fun h => hx_not (h ▸ hy), hxr.symm⟩

theorem wireComp_rank_bound {N : ℕ} {L : List Ent} (hr : Red L) (r : Fn)
    [DecidablePred (fun e : Ent => WireComp L e.1 r)]
    (V : Finset (Fin N)) (hVne : V.Nonempty)
    (hV : ∀ v ∈ V, WireComp L (Proj v.val) r)
    (Q : Finset Fn) (hQ : ∀ u ∈ Q, Credit (L.filter fun e => WireComp L e.1 r) u) :
    (V.card - 1) + Q.card ≤ (L.filter fun e => WireComp L e.1 r).length := by
  classical
  let LU := L.filter fun e => WireComp L e.1 r
  have hrU : Red LU := red_wireComp_filter hr r
  obtain ⟨E, size, restore⟩ := drop_forks hrU Q hQ
  obtain ⟨v0, hv0⟩ := hVne
  let xs := (V.erase v0).toList
  have hnd : xs.Nodup := Finset.nodup_toList _
  have hv0_not : v0 ∉ xs := by simp [xs]
  let F := xs.map fun v => (v, v0)
  have hF : FreshPairs F := star_fresh v0 xs hnd hv0_not
  let var (a : Fin N) := Proj a.val
  let B := F.map fun p => (var p.1, var p.2)
  let A := LU.map (fun e => (e.1, e.2.1)) ++ B
  have hB : FreshPairs B := fresh_map var (fun _ _ h => Fin.ext (proj_inj h)) F hF
  have hA : FreshPairs A := gate_fresh B hB (by
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩⟩) LU hrU
  have hlink_in : ∀ u v, Link L u v → WireComp L u r → Link LU u v := by
    intro u v ⟨e, he, rd, eq⟩ hu
    have hv' : WireComp L e.1 r :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e, he, rd, rfl⟩)) hu
    exact ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hv'⟩, rd, eq⟩
  have hwc_in : ∀ u v, WireComp L u v → WireComp L u r → WireComp LU u v := by
    intro u v huv
    induction huv with
    | rel a b hab =>
      intro ha
      exact Relation.EqvGen.rel _ _ (hlink_in a b hab ha)
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm a b hab ih =>
      intro hb
      have ha : WireComp L a r := Relation.EqvGen.trans _ _ _ hab hb
      exact Relation.EqvGen.symm _ _ (ih ha)
    | trans a b c hab hbc ih1 ih2 =>
      intro ha
      have hb : WireComp L b r := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hab) ha
      exact Relation.EqvGen.trans _ _ _ (ih1 ha) (ih2 hb)
  have bd := compare_edges A E hA (by
    intro col same p hp
    have wire := restore col same
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact (wire _ _ ⟨e, he, Or.inl rfl, rfl⟩).symm
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
      have hvV : v ∈ V := (Finset.mem_erase.mp (Finset.mem_toList.mp hv)).2
      have hwc : WireComp L (var v) (var v0) :=
        Relation.EqvGen.trans _ _ _ (hV v hvV) (Relation.EqvGen.symm _ _ (hV v0 hv0))
      exact wireComp_color col wire (hwc_in _ _ hwc (hV v hvV)))
  have hBlen : B.length = V.card - 1 := by
    simp only [B, F, xs, List.length_map, Finset.length_toList, Finset.card_erase_of_mem hv0]
  simp only [A, List.length_append, List.length_map, hBlen] at bd
  change (V.card - 1) + Q.card ≤ LU.length
  omega

def LoneTreeStatement : Prop :=
  ∀ (s : ℕ) (N : ℕ) (side : Fin N → Bool) (K : SimpleGraph (Fin N)) [DecidableRel K.Adj],
    Forest K → (∀ u v, K.Adj u v → side u ≠ side v) →
    2 ≤ N → (∀ u v : Fin N, GReach K u v) →
    ∀ (k : ℕ) (M : Finset (Fin N × Fin N)),
      1 ≤ k → M.card = 2 * k →
      (∀ p ∈ M, side p.1 = false ∧ side p.2 = true ∧ K.Adj p.1 p.2) →
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → Apart p q) →
      ∀ (C : Circuit), Monotone2 C → C.size ≤ s →
        BipPT side K.Adj (W C N C.output) →
        N - 1 + k ≤ s

theorem proj_ne_const (k : ℕ) (c : Bool) : Proj k ≠ (fun _ => c) := by
  intro h
  have h1 := congrFun h (fun _ => !c)
  simp [Proj] at h1

theorem wireComp_no_const {L : List Ent} (hr : Red L) {u v : Fn} (h : WireComp L u v) :
    (∀ c : Bool, u ≠ fun _ => c) ↔ (∀ c : Bool, v ≠ fun _ => c) := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, he, rd, rfl⟩ := hab
    constructor
    · intro _ c hce
      exact hr.2.1 e he (Or.inl ⟨c, hce⟩)
    · intro _ c hca
      rcases rd with rfl | rfl
      · exact (red_no_const hr e he c).1 hca
      · exact (red_no_const hr e he c).2 hca
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem filter_sum_le_length {α β : Type} [DecidableEq β]
    (l : List α) (f : α → β) (S : Finset β) :
    ∑ b ∈ S, (l.filter fun x => decide (f x = b)).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hsplit : ∑ b ∈ S, ((a :: l).filter fun x => decide (f x = b)).length =
        ∑ b ∈ S, (if f a = b then 1 else 0) +
        ∑ b ∈ S, (l.filter fun x => decide (f x = b)).length := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      simp only [List.filter_cons, decide_eq_true_eq]
      split_ifs <;> simp [Nat.add_comm]
    rw [hsplit]
    have h1 : ∑ b ∈ S, (if f a = b then (1 : ℕ) else 0) ≤ 1 := by
      by_cases hm : f a ∈ S
      · rw [Finset.sum_ite_eq S (f a) (fun _ => (1 : ℕ)), ite_eq_left hm]
      · rw [Finset.sum_ite_eq S (f a) (fun _ => (1 : ℕ)), ite_eq_right hm]; omega
    simp only [List.length_cons]
    omega

theorem wireComp_relValid {N m : ℕ} {L : List Ent} (hr : Red L)
    (hb : ∀ e ∈ L, ∀ i : ℕ, Reads e (Proj i) → i < N)
    (r : Fn) (hr_nc : ∀ c : Bool, r ≠ fun _ => c)
    (emb : Fin m → Fin N)
    (hemb : ∀ v : Fin N, WireComp L (Proj v.val) r → ∃ i : Fin m, emb i = v)
    [DecidablePred (fun e : Ent => WireComp L e.1 r)] :
    RelValid (fun i : Fin m => Proj (emb i).val) (L.filter fun e => WireComp L e.1 r) := by
  have go : ∀ K : List Ent, (∀ e ∈ K, e ∈ L) → Valid K →
      (∀ e ∈ K, ∀ c : Bool, e.2.1 ≠ (fun _ => c) ∧ e.2.2.1 ≠ (fun _ => c)) →
      (∀ e ∈ K, ∀ i : ℕ, Reads e (Proj i) → i < N) →
      RelValid (fun i : Fin m => Proj (emb i).val) (K.filter fun e => WireComp L e.1 r) := by
    intro K
    induction K with
    | nil => intro _ _ _ _; trivial
    | cons e K ih =>
      intro hsub hv hnc hlt
      have tail := ih (fun d hd => hsub d (List.mem_cons_of_mem _ hd)) hv.1
        (fun d hd => hnc d (List.mem_cons_of_mem _ hd))
        (fun d hd => hlt d (List.mem_cons_of_mem _ hd))
      by_cases hp : WireComp L e.1 r
      · rw [List.filter_cons_of_pos (by simpa using hp)]
        have hop (u : Fn) (su : Src K u) (rd : Reads e u) :
            RelSrc (fun i : Fin m => Proj (emb i).val) (K.filter fun d => WireComp L d.1 r) u := by
          have hu_wc : WireComp L u r :=
            Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨e, hsub e List.mem_cons_self, rd, rfl⟩) hp
          rcases su with (⟨c, rfl⟩ | ⟨k, rfl⟩) | ⟨d, hd, rfl⟩
          · exact ((wireComp_no_const hr hu_wc).mpr hr_nc c rfl).elim
          · have hk : k < N := hlt e List.mem_cons_self k rd
            obtain ⟨i, hi⟩ := hemb ⟨k, hk⟩ hu_wc
            exact Or.inl ⟨i, by dsimp only; rw [hi]⟩
          · exact Or.inr ⟨d, List.mem_filter.mpr ⟨hd, decide_eq_true hu_wc⟩, rfl⟩
        exact ⟨tail, hv.2.1, hop _ hv.2.2.1 (Or.inl rfl), hop _ hv.2.2.2 (Or.inr rfl)⟩
      · simpa [List.filter_cons, hp] using tail
  exact go L (fun _ h => h) hr.1 (red_no_const hr) hb

theorem wire_component_bound (hLone : LoneTreeStatement)
    {N s : ℕ} (side : Fin N → Bool) (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hf : Forest H) (hbip : ∀ u v, H.Adj u v → side u ≠ side v)
    (hact : ∀ u : Fin N, ∃ v, H.Adj u v)
    (M : Finset (Fin N × Fin N))
    (hM_ok : ∀ p ∈ M, side p.1 = false ∧ side p.2 = true ∧ H.Adj p.1 p.2)
    (hM_ap : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Apart p q)
    (hM_cov : ∀ v : Fin N, ∃ p ∈ M, GReach H v p.1)
    {f : Fn} {L : List Ent} {T : List Fn}
    (hr : Red L) (hb : Bundle f L T) (bd : L.length + T.length ≤ s) (best : Best f s L)
    (ptf : BipPT side H.Adj f)
    (hdep : ∀ y z : ℕ → Bool, (∀ k < N, y k = z k) → f y = f z) :
    N + H.edgeFinset.card + M.card ≤ 2 * (L.length + T.length) := by
  classical
  have hadj_wc : ∀ a b : Fin N, H.Adj a b → WireComp L (Proj a.val) (Proj b.val) := by
    intro a b hab
    obtain ⟨t, ht, on⟩ := bip_bundle_term hb ptf (hbip a b hab) hab
    have hconn (x y : Fin N) (hon : t (pr x.val y.val) = true) : WireComp L (Proj x.val) t := by
      have diff : t (pt y.val) ≠ t (pr x.val y.val) := by
        rw [bip_term_off hb ptf ht y, hon]; decide
      exact wireComp_of_reaches (reaches_input hb.1 (hb.2.1 t ht) (pair_away x.val y.val) diff)
    exact Relation.EqvGen.trans _ _ _ (hconn a b on)
      (Relation.EqvGen.symm _ _ (hconn b a (pair_comm _ _ ▸ on)))
  have hreach_wc : ∀ a b : Fin N, GReach H a b → WireComp L (Proj a.val) (Proj b.val) := by
    intro a b h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ step ih => exact Relation.EqvGen.trans _ _ _ ih (hadj_wc _ _ step)
  let cls (v : Fin N) : Finset (Fin N) :=
    Finset.univ.filter fun u => WireComp L (Proj u.val) (Proj v.val)
  let Uset : Finset (Finset (Fin N)) := Finset.univ.image cls
  have hcls_mem : ∀ v : Fin N, v ∈ cls v := fun v =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩
  have hcls_eq : ∀ u v : Fin N, u ∈ cls v → cls u = cls v := by
    intro u v huv
    have hw : WireComp L (Proj u.val) (Proj v.val) := (Finset.mem_filter.mp huv).2
    ext x
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => Relation.EqvGen.trans _ _ _ hx hw,
      fun hx => Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.symm _ _ hw)⟩
  let clsFn (w : Fn) : Finset (Fin N) :=
    Finset.univ.filter fun u => WireComp L (Proj u.val) w
  have hclsFn_eq : ∀ U ∈ Uset, ∀ v ∈ U, ∀ w : Fn,
      WireComp L w (Proj v.val) → clsFn w = U := by
    intro U hU v hv w hw
    obtain ⟨v0, _, rfl⟩ := Finset.mem_image.mp hU
    have hvv0 : WireComp L (Proj v.val) (Proj v0.val) := (Finset.mem_filter.mp hv).2
    ext u
    simp only [clsFn, cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hu => Relation.EqvGen.trans _ _ _ hu (Relation.EqvGen.trans _ _ _ hw hvv0),
      fun hu => Relation.EqvGen.trans _ _ _ hu
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ hw hvv0))⟩
  have hclsFn_iff : ∀ U ∈ Uset, ∀ v ∈ U, ∀ w : Fn,
      clsFn w = U ↔ WireComp L w (Proj v.val) := by
    intro U hU v hv w
    constructor
    · intro h
      have hv' : v ∈ clsFn w := h.symm ▸ hv
      exact Relation.EqvGen.symm _ _ (Finset.mem_filter.mp hv').2
    · exact hclsFn_eq U hU v hv w
  obtain ⟨Q, hQ⟩ := credit_finite L
  let LU (U : Finset (Fin N)) := L.filter fun e => decide (clsFn e.1 = U)
  let TU (U : Finset (Fin N)) := T.filter fun t => decide (clsFn t = U)
  let MU (U : Finset (Fin N)) := M.filter fun p => p.1 ∈ U
  let EU (U : Finset (Fin N)) := H.edgeFinset.filter fun s => ∀ v ∈ s, v ∈ U
  have hperU : ∀ U ∈ Uset, U.card + (EU U).card + (MU U).card ≤
      2 * ((LU U).length + (TU U).length) := by
    intro U hU
    obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp hU
    have hr0U : r0 ∈ cls r0 := hcls_mem r0
    have hUmem : cls r0 ∈ Uset := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hU_eq : ∀ u : Fin N, u ∈ cls r0 ↔ WireComp L (Proj u.val) (Proj r0.val) := fun u => by
      simp [cls]
    have hLU_eq : LU (cls r0) = L.filter (fun e => WireComp L e.1 (Proj r0.val)) := by
      unfold LU
      congr 1; funext e; rw [decide_eq_decide]; exact hclsFn_iff (cls r0) hUmem r0 hr0U e.1
    have hTU_eq : TU (cls r0) = T.filter (fun t => WireComp L t (Proj r0.val)) := by
      unfold TU
      congr 1; funext t; rw [decide_eq_decide]; exact hclsFn_iff (cls r0) hUmem r0 hr0U t
    let QU := Q.filter fun u => WireComp L u (Proj r0.val)
    have hQU_cred : ∀ u ∈ QU, Credit (L.filter fun e => WireComp L e.1 (Proj r0.val)) u := by
      intro u hu
      obtain ⟨huQ, huW⟩ := Finset.mem_filter.mp hu
      obtain ⟨d, hd, e, he, hne, rd, re, t, pd, pe⟩ := (hQ u).mp huQ
      have hwc_of_link : ∀ x y, Link L x y → WireComp L x (Proj r0.val) →
          Link (L.filter fun g => WireComp L g.1 (Proj r0.val)) x y ∧ WireComp L y (Proj r0.val) := by
        intro x y ⟨g, hg, rg, heq⟩ hx
        subst heq
        have hy : WireComp L g.1 (Proj r0.val) :=
          Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨g, hg, rg, rfl⟩)) hx
        exact ⟨⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true hy⟩, rg, rfl⟩, hy⟩
      have hreach_in : ∀ x y, Reaches L x y → WireComp L x (Proj r0.val) →
          Reaches (L.filter fun g => WireComp L g.1 (Proj r0.val)) x y := by
        intro x y hxy hx
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | tail hxz step ih =>
          have hz : WireComp L _ (Proj r0.val) :=
            Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (wireComp_of_reaches hxz)) hx
          exact ih.tail (hwc_of_link _ _ step hz).1
      have hdW : WireComp L d.1 (Proj r0.val) :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨d, hd, rd, rfl⟩)) huW
      have heW : WireComp L e.1 (Proj r0.val) :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e, he, re, rfl⟩)) huW
      exact ⟨d, List.mem_filter.mpr ⟨hd, decide_eq_true hdW⟩,
        e, List.mem_filter.mpr ⟨he, decide_eq_true heW⟩, hne, rd, re, t,
        hreach_in _ _ pd hdW, hreach_in _ _ pe heW⟩
    have hrank : ((cls r0).card - 1) + QU.card ≤ (LU (cls r0)).length := by
      rw [hLU_eq]
      exact wireComp_rank_bound hr (Proj r0.val) (cls r0) ⟨r0, hr0U⟩
        (fun v hv => (hU_eq v).mp hv) QU hQU_cred
    have hmatch : (MU (cls r0)).card ≤ 2 * (QU.card + (TU (cls r0)).length) := by
      let pick (p : Fin N × Fin N) : (Fn ⊕ Fn) × Bool :=
        if h : side p.1 = false ∧ side p.2 = true ∧ H.Adj p.1 p.2 then
          (bip_get_charge hb bd best ptf p h.1 h.2.1 h.2.2).choose
        else (.inl Zero, false)
      have claim (p) (hp : p ∈ MU (cls r0)) : BipCharge L T p (pick p) := by
        have hpM := (Finset.mem_filter.mp hp).1
        have hok := hM_ok p hpM
        simpa [pick, hok] using (bip_get_charge hb bd best ptf p hok.1 hok.2.1 hok.2.2).choose_spec
      have into (p) (hp : p ∈ MU (cls r0)) :
          pick p ∈ (QU.disjSum (TU (cls r0)).toFinset) ×ˢ (Finset.univ : Finset Bool) := by
        have hpU : p.1 ∈ cls r0 := (Finset.mem_filter.mp hp).2
        have hp1W : WireComp L (Proj p.1.val) (Proj r0.val) := (hU_eq p.1).mp hpU
        have hpM := (Finset.mem_filter.mp hp).1
        have hp2W : WireComp L (Proj p.2.val) (Proj r0.val) :=
          Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hadj_wc p.1 p.2 (hM_ok p hpM).2.2)) hp1W
        have c := claim p hp
        simp only [Finset.mem_product, Finset.mem_univ, and_true]
        rcases hh : pick p with ⟨u | t, b⟩
        · rw [hh] at c
          have hwc_u : WireComp L u (Proj r0.val) ∧ Credit L u := by
            cases b
            · obtain ⟨t, ht, on, fork⟩ := c
              have hcredit := fork_credit fork
              have hpt : WireComp L (Proj p.1.val) t := by
                have diff : t (pt p.2.val) ≠ t (pr p.1.val p.2.val) := by
                  rw [bip_term_off hb ptf ht p.2, on]; decide
                exact wireComp_of_reaches (reaches_input hb.1 (hb.2.1 t ht) (pair_away p.1.val p.2.val) diff)
              obtain ⟨_, _, _, _, d, hd, _, _, _, rd, _⟩ := fork
              obtain ⟨hdL, hdt⟩ := cone_mem.mp hd
              have hut : WireComp L u t :=
                Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨d, hdL, rd, rfl⟩) (wireComp_of_reaches hdt)
              exact ⟨Relation.EqvGen.trans _ _ _ hut
                (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hpt) hp1W), hcredit⟩
            · obtain ⟨t, ht, on, fork⟩ := c
              have hcredit := fork_credit fork
              have hpt : WireComp L (Proj p.2.val) t := by
                have diff : t (pt p.1.val) ≠ t (pr p.2.val p.1.val) := by
                  rw [bip_term_off hb ptf ht p.1, pair_comm, on]; decide
                exact wireComp_of_reaches (reaches_input hb.1 (hb.2.1 t ht) (pair_away p.2.val p.1.val) diff)
              obtain ⟨_, _, _, _, d, hd, _, _, _, rd, _⟩ := fork
              obtain ⟨hdL, hdt⟩ := cone_mem.mp hd
              have hut : WireComp L u t :=
                Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨d, hdL, rd, rfl⟩) (wireComp_of_reaches hdt)
              exact ⟨Relation.EqvGen.trans _ _ _ hut
                (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hpt) hp2W), hcredit⟩
          exact Finset.mem_disjSum.mpr (Or.inl ⟨u, Finset.mem_filter.mpr ⟨(hQ u).mpr hwc_u.2, hwc_u.1⟩, rfl⟩)
        · rw [hh] at c
          have hwc_t : t ∈ T ∧ WireComp L t (Proj r0.val) := by
            cases b
            · obtain ⟨ht, w, hw, ew, op, ha, hb'⟩ := c
              have hon : t (pr p.1.val p.2.val) = true := by
                rw [← ew, ent_eq hb.1 hw]
                have left := src_mono hb.1 (source_operand hb.1 hw (Or.inl rfl : Reads w w.2.1))
                have right := src_mono hb.1 (source_operand hb.1 hw (Or.inr rfl : Reads w w.2.2.1))
                simp [bop, op, pair_mono_left left _ _ ha, pair_mono_right right _ _ hb']
              have diff : t (pt p.2.val) ≠ t (pr p.1.val p.2.val) := by
                rw [bip_term_off hb ptf ht p.2, hon]; decide
              have hpt := wireComp_of_reaches (reaches_input hb.1 (hb.2.1 t ht) (pair_away p.1.val p.2.val) diff)
              exact ⟨ht, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hpt) hp1W⟩
            · obtain ⟨ht, w, hw, ew, op, hb', ha⟩ := c
              have hon : t (pr p.1.val p.2.val) = true := by
                rw [← ew, ent_eq hb.1 hw]
                have left := src_mono hb.1 (source_operand hb.1 hw (Or.inl rfl : Reads w w.2.1))
                have right := src_mono hb.1 (source_operand hb.1 hw (Or.inr rfl : Reads w w.2.2.1))
                simp [bop, op, pair_mono_right left _ _ hb', pair_mono_left right _ _ ha]
              have diff : t (pt p.2.val) ≠ t (pr p.1.val p.2.val) := by
                rw [bip_term_off hb ptf ht p.2, hon]; decide
              have hpt := wireComp_of_reaches (reaches_input hb.1 (hb.2.1 t ht) (pair_away p.1.val p.2.val) diff)
              exact ⟨ht, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hpt) hp1W⟩
          rw [hTU_eq]
          exact Finset.mem_disjSum.mpr (Or.inr ⟨t, List.mem_toFinset.mpr
            (List.mem_filter.mpr ⟨hwc_t.1, decide_eq_true hwc_t.2⟩), rfl⟩)
      have hinj : Set.InjOn pick (MU (cls r0)) := by
        intro a ha b hb' heq
        by_contra hne
        have haM := (Finset.mem_filter.mp ha).1
        have hbM := (Finset.mem_filter.mp hb').1
        have hokA := hM_ok a haM
        have hokB := hM_ok b hbM
        have cb := claim b hb'
        rw [← heq] at cb
        exact bip_different_charges hf hr hb ptf hokA.1 hokA.2.1 hokA.2.2
          hokB.1 hokB.2.1 hokB.2.2 (hM_ap a haM b hbM hne) _ (claim a ha) cb
      have hsize := Finset.card_le_card_of_injOn pick into hinj
      rw [Finset.card_product, Finset.card_disjSum, Finset.card_univ, Fintype.card_bool] at hsize
      have := List.toFinset_card_le (TU (cls r0))
      omega
    let nU := (cls r0).card
    let eqv : Fin nU ≃ cls r0 := (Fintype.equivFinOfCardEq (by simp [nU])).symm
    let emb : Fin nU → Fin N := fun i => (eqv i).val
    have hemb_inj : Function.Injective emb := fun i j h => eqv.injective (Subtype.ext h)
    have hemb_mem : ∀ i, emb i ∈ cls r0 := fun i => (eqv i).property
    let HU : SimpleGraph (Fin nU) := {
      Adj := fun i j => H.Adj (emb i) (emb j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => H.irrefl h⟩
    }
    have hfU : Forest HU := fun S hS => by
      obtain ⟨v, hv, hleaf⟩ := hf (S.image emb) (Finset.image_nonempty.mpr hS)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨i, hi, fun a ha b hb hia hib =>
        hemb_inj (hleaf _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) hia hib)⟩
    have hEU_eq : HU.edgeFinset.card = (EU (cls r0)).card := by
      refine Finset.card_bij (fun s _ => s.map emb) ?_ ?_ ?_
      · intro s hs
        refine Sym2.inductionOn s ?_ hs
        intro i j hij
        rw [SimpleGraph.mem_edgeFinset] at hij
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hij, ?_⟩
        intro v hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hemb_mem i
        · exact hemb_mem j
      · intro s1 _ s2 _ h; exact Sym2.map.injective hemb_inj h
      · intro s hs
        refine Sym2.inductionOn s ?_ hs
        intro a b hab
        obtain ⟨hE, hin⟩ := Finset.mem_filter.mp hab
        have haU : a ∈ cls r0 := hin a (Sym2.mem_mk_left a b)
        have hbU : b ∈ cls r0 := hin b (Sym2.mem_mk_right a b)
        let i := eqv.symm ⟨a, haU⟩
        let j := eqv.symm ⟨b, hbU⟩
        have hi : emb i = a := congrArg Subtype.val (eqv.apply_symm_apply ⟨a, haU⟩)
        have hj : emb j = b := congrArg Subtype.val (eqv.apply_symm_apply ⟨b, hbU⟩)
        refine ⟨s(i, j), ?_, by simp [hi, hj]⟩
        rw [SimpleGraph.mem_edgeFinset]
        show H.Adj (emb i) (emb j)
        rw [hi, hj]
        exact SimpleGraph.mem_edgeFinset.mp hE
    have hEuler := forest_edge_comp_sum HU hfU
    rw [hEU_eq] at hEuler
    have hcomp_pos : 1 ≤ (compFinset HU).card := by
      have hnU_pos : 0 < nU := Finset.card_pos.mpr ⟨r0, hr0U⟩
      exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, hnU_pos⟩ : Fin nU))⟩
    by_cases hc2 : 2 ≤ (compFinset HU).card
    · omega
    · have hc1 : (compFinset HU).card = 1 := by omega
      by_cases hodd : (MU (cls r0)).card % 2 = 1
      · omega
      ·
        have hconn : ∀ i j : Fin nU, GReach HU i j := by
          intro i j
          have h1 : Finset.univ.filter (GReach HU i) ∈ compFinset HU :=
            Finset.mem_image_of_mem _ (Finset.mem_univ i)
          have h2 : Finset.univ.filter (GReach HU j) ∈ compFinset HU :=
            Finset.mem_image_of_mem _ (Finset.mem_univ j)
          have heq := Finset.card_le_one.mp (by omega : (compFinset HU).card ≤ 1) _ h1 _ h2
          have hj : j ∈ Finset.univ.filter (GReach HU i) := by
            rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
          exact (Finset.mem_filter.mp hj).2
        have h2nU : 2 ≤ nU := by
          obtain ⟨w, hr0w⟩ := hact r0
          have hwU : w ∈ cls r0 := (hU_eq w).mpr (Relation.EqvGen.symm _ _ (hadj_wc r0 w hr0w))
          have hne : r0 ≠ w := fun h => H.irrefl (h ▸ hr0w)
          have hsub : ({r0, w} : Finset (Fin N)) ⊆ cls r0 := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hr0U
            · exact (Finset.mem_singleton.mp hx) ▸ hwU
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hne] at this
          exact this
        have hMU_pos : 1 ≤ (MU (cls r0)).card := by
          obtain ⟨p, hpM, hreach⟩ := hM_cov r0
          have hp1U : p.1 ∈ cls r0 := (hU_eq p.1).mpr (Relation.EqvGen.symm _ _ (hreach_wc r0 p.1 hreach))
          exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpM, hp1U⟩⟩
        let k := (MU (cls r0)).card / 2
        have hk1 : 1 ≤ k := by omega
        have hk2 : (MU (cls r0)).card = 2 * k := by omega
        let M' : Finset (Fin nU × Fin nU) := (MU (cls r0)).attach.image fun ⟨p, hp⟩ =>
          have hp1 : p.1 ∈ cls r0 := (Finset.mem_filter.mp hp).2
          have hpM : p ∈ M := (Finset.mem_filter.mp hp).1
          have hp2 : p.2 ∈ cls r0 := (hU_eq p.2).mpr
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hadj_wc p.1 p.2 (hM_ok p hpM).2.2))
              ((hU_eq p.1).mp hp1))
          (eqv.symm ⟨p.1, hp1⟩, eqv.symm ⟨p.2, hp2⟩)
        have hM'card : M'.card = 2 * k := by
          rw [← hk2]
          unfold M'
          rw [Finset.card_image_of_injective, Finset.card_attach]
          rintro ⟨⟨a1, a2⟩, ha⟩ ⟨⟨b1, b2⟩, hb'⟩ heq
          obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          have ha1 : a1 = b1 := congrArg Subtype.val (eqv.symm.injective h1)
          have ha2 : a2 = b2 := congrArg Subtype.val (eqv.symm.injective h2)
          exact Subtype.ext (Prod.ext ha1 ha2)
        have hM'ok : ∀ q ∈ M', side (emb q.1) = false ∧ side (emb q.2) = true ∧ HU.Adj q.1 q.2 := by
          intro q hq
          obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hq
          have hpM := (Finset.mem_filter.mp hp).1
          have hok := hM_ok p hpM
          have h1 : emb (eqv.symm ⟨p.1, (Finset.mem_filter.mp hp).2⟩) = p.1 :=
            congrArg Subtype.val (eqv.apply_symm_apply _)
          have hp2 : p.2 ∈ cls r0 := (hU_eq p.2).mpr
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hadj_wc p.1 p.2 hok.2.2))
              ((hU_eq p.1).mp (Finset.mem_filter.mp hp).2))
          have h2 : emb (eqv.symm ⟨p.2, hp2⟩) = p.2 :=
            congrArg Subtype.val (eqv.apply_symm_apply _)
          exact ⟨by rw [h1]; exact hok.1, by rw [h2]; exact hok.2.1,
            by show H.Adj _ _; rw [h1, h2]; exact hok.2.2⟩
        have hM'ap : ∀ q1 ∈ M', ∀ q2 ∈ M', q1 ≠ q2 → Apart q1 q2 := by
          intro q1 hq1 q2 hq2 hne
          obtain ⟨⟨p1, hp1⟩, _, rfl⟩ := Finset.mem_image.mp hq1
          obtain ⟨⟨p2, hp2⟩, _, rfl⟩ := Finset.mem_image.mp hq2
          have hpne : p1 ≠ p2 := by
            intro h; subst h; exact hne rfl
          have hap := hM_ap p1 (Finset.mem_filter.mp hp1).1 p2 (Finset.mem_filter.mp hp2).1 hpne
          refine ⟨fun h => hap.1 (congrArg Subtype.val (eqv.symm.injective h)),
            fun h => hap.2.1 (congrArg Subtype.val (eqv.symm.injective h)),
            fun h => hap.2.2.1 (congrArg Subtype.val (eqv.symm.injective h)),
            fun h => hap.2.2.2 (congrArg Subtype.val (eqv.symm.injective h))⟩
        let leaf : Fin nU → Fn := fun i => Proj (emb i).val
        have hRelV : RelValid leaf (LU (cls r0)) := by
          rw [hLU_eq]
          exact wireComp_relValid hr (fun e he i rd => by
            by_contra hlt
            exact no_unused_proj hb bd best hdep he (by omega) rd)
            (Proj r0.val) (proj_ne_const r0.val) emb (fun v hv =>
              ⟨eqv.symm ⟨v, (hU_eq v).mpr hv⟩, congrArg Subtype.val (eqv.apply_symm_apply _)⟩)
        have hTU_ne : TU (cls r0) ≠ [] := by
          obtain ⟨w, hr0w⟩ := hact r0
          obtain ⟨t, ht, on⟩ := bip_bundle_term hb ptf (hbip r0 w hr0w) hr0w
          have diff : t (pt w.val) ≠ t (pr r0.val w.val) := by
            rw [bip_term_off hb ptf ht w, on]; decide
          have hpt := wireComp_of_reaches (reaches_input hb.1 (hb.2.1 t ht) (pair_away r0.val w.val) diff)
          have hmem : t ∈ TU (cls r0) := by
            rw [hTU_eq]
            exact List.mem_filter.mpr ⟨ht, decide_eq_true (Relation.EqvGen.symm _ _ hpt)⟩
          exact List.ne_nil_of_mem hmem
        have hTU_src : ∀ t ∈ TU (cls r0), RelSrc leaf (LU (cls r0)) t := by
          intro t ht
          rw [hTU_eq] at ht
          obtain ⟨htT, htW⟩ := List.mem_filter.mp ht
          have htW' : WireComp L t (Proj r0.val) := of_decide_eq_true htW
          rcases hb.2.1 t htT with (⟨c, rfl⟩ | ⟨k', rfl⟩) | ⟨d, hd, rfl⟩
          · exact ((wireComp_no_const hr htW').mpr (proj_ne_const r0.val) c rfl).elim
          · exfalso
            by_cases hklt : k' < N
            · have := bip_term_off hb ptf htT ⟨k', hklt⟩
              simp [pt] at this
            · have hno : ∀ v, ¬ Link L (Proj k') v := by
                intro v ⟨e, he, rd, _⟩
                exact no_unused_proj hb bd best hdep he (by omega) rd
              have hno_in : ∀ u, ¬ Link L u (Proj k') := by
                intro u ⟨e, he, _, eq⟩
                exact hr.2.1 e he (Or.inr ⟨k', eq⟩)
              have heq : Proj k' = Proj r0.val := by
                have go : ∀ a b, WireComp L a b → a = Proj k' → b = Proj k' := by
                  intro a b h
                  induction h with
                  | rel x y hxy =>
                    intro hx; subst hx; exact (hno y hxy).elim
                  | refl _ => exact id
                  | symm x y hxy ih =>
                    intro hy
                    clear ih
                    induction hxy with
                    | rel a b hab => subst hy; exact (hno_in a hab).elim
                    | refl _ => exact hy
                    | symm a b hab ih1 =>
                      exact (by
                        have : ∀ x y, WireComp L x y → (x = Proj k' ↔ y = Proj k') := by
                          intro x y hw
                          induction hw with
                          | rel p q hpq =>
                            exact ⟨fun hp => (hno q (hp ▸ hpq)).elim, fun hq => (hno_in p (hq ▸ hpq)).elim⟩
                          | refl _ => exact Iff.rfl
                          | symm _ _ _ i => exact i.symm
                          | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
                        exact (this a b hab).mp hy)
                    | trans a b c hab hbc ih1 ih2 =>
                      have : ∀ x y, WireComp L x y → (x = Proj k' ↔ y = Proj k') := by
                        intro x y hw
                        induction hw with
                        | rel p q hpq =>
                          exact ⟨fun hp => (hno q (hp ▸ hpq)).elim, fun hq => (hno_in p (hq ▸ hpq)).elim⟩
                        | refl _ => exact Iff.rfl
                        | symm _ _ _ i => exact i.symm
                        | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
                      exact (this a c (Relation.EqvGen.trans _ _ _ hab hbc)).mpr hy
                  | trans x y z hxy hyz ih1 ih2 => intro hx; exact ih2 (ih1 hx)
                exact (go _ _ htW' rfl).symm
              have := proj_inj heq
              have := r0.isLt
              omega
          · rw [hLU_eq]
            exact Or.inr ⟨d, List.mem_filter.mpr ⟨hd, decide_eq_true htW'⟩, rfl⟩
        obtain ⟨CU, hCUm, hCUs, hCUev⟩ := bundle_to_circuit leaf (LU (cls r0)) (TU (cls r0)) hRelV hTU_ne hTU_src
        have hCU_bipPT : BipPT (fun i => side (emb i)) HU.Adj (W CU nU CU.output) := by
          refine ⟨wire_mono CU hCUm _ _, ?_, ?_⟩
          · intro i
            change CU.eval (List.ofFn fun j : Fin nU => pt i.val j.val) = false
            rw [hCUev (fun j => pt i.val j.val) (pt (emb i).val) (fun j => by
              simp only [leaf, pt, decide_eq_decide]
              constructor
              · intro h; exact congrArg Fin.val (hemb_inj (Fin.ext h))
              · intro h; rw [Fin.ext h])]
            rw [decide_eq_false_iff_not]
            rintro ⟨t, ht, hton⟩
            rw [hTU_eq] at ht
            have := bip_term_off hb ptf (List.mem_filter.mp ht).1 (emb i)
            rw [this] at hton
            exact Bool.false_ne_true hton
          · intro i j hij
            change CU.eval (List.ofFn fun a : Fin nU => pr i.val j.val a.val) = true ↔ H.Adj (emb i) (emb j)
            rw [hCUev (fun a => pr i.val j.val a.val) (pr (emb i).val (emb j).val) (fun a => by
              simp only [leaf, pr, decide_eq_decide]
              constructor
              · rintro (h | h)
                · exact Or.inl (congrArg Fin.val (hemb_inj (Fin.ext h)))
                · exact Or.inr (congrArg Fin.val (hemb_inj (Fin.ext h)))
              · rintro (h | h)
                · exact Or.inl (congrArg Fin.val (congrArg emb (Fin.ext h)))
                · exact Or.inr (congrArg Fin.val (congrArg emb (Fin.ext h))))]
            rw [decide_eq_true_eq]
            constructor
            · rintro ⟨t, ht, hton⟩
              rw [hTU_eq] at ht
              exact bip_term_edge hb ptf (List.mem_filter.mp ht).1 hij hton
            · intro hadj
              obtain ⟨t, ht, hton⟩ := bip_bundle_term hb ptf hij hadj
              have diff : t (pt (emb j).val) ≠ t (pr (emb i).val (emb j).val) := by
                rw [bip_term_off hb ptf ht (emb j), hton]; decide
              have hpt := wireComp_of_reaches (reaches_input hb.1 (hb.2.1 t ht)
                (pair_away (emb i).val (emb j).val) diff)
              have htW : WireComp L t (Proj r0.val) :=
                Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hpt) ((hU_eq (emb i)).mp (hemb_mem i))
              exact ⟨t, by rw [hTU_eq]; exact List.mem_filter.mpr ⟨ht, decide_eq_true htW⟩, hton⟩
        have hLbd := hLone ((LU (cls r0)).length + (TU (cls r0)).length - 1) nU
          (fun i => side (emb i)) HU hfU (fun i j h => hbip _ _ h) h2nU hconn
          k M' hk1 hM'card hM'ok hM'ap CU hCUm (le_of_eq hCUs) hCU_bipPT
        have hTpos : 1 ≤ (TU (cls r0)).length := List.length_pos_iff.mpr hTU_ne
        omega
  have hsum := Finset.sum_le_sum hperU
  have hsumV : ∑ U ∈ Uset, U.card = N := by
    have hbi : (Finset.univ : Finset (Fin N)) = Uset.biUnion id := by
      ext v; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
      exact ⟨cls v, Finset.mem_image_of_mem _ (Finset.mem_univ v), hcls_mem v⟩
    have hdisj : (Uset : Set (Finset (Fin N))).PairwiseDisjoint id := by
      intro U1 hU1 U2 hU2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp hU1
      obtain ⟨r2, _, rfl⟩ := Finset.mem_image.mp hU2
      exact hne ((hcls_eq v r1 hv1).symm.trans (hcls_eq v r2 hv2))
    have := congrArg Finset.card hbi
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hdisj] at this
    exact this.symm
  have hsumE : ∑ U ∈ Uset, (EU U).card = H.edgeFinset.card := by
    have hbi : H.edgeFinset = Uset.biUnion EU := by
      ext s
      refine Sym2.inductionOn s ?_
      intro a b
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_biUnion, EU, Finset.mem_filter]
      constructor
      · intro hab
        refine ⟨cls a, Finset.mem_image_of_mem _ (Finset.mem_univ a), hab, fun v hv => ?_⟩
        rcases Sym2.mem_iff.mp hv with hv | hv
        · rw [hv]; exact hcls_mem a
        · rw [hv]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.symm _ _ (hadj_wc a b hab)⟩
      · rintro ⟨_, _, hab, _⟩; exact hab
    have hdisj : (Uset : Set (Finset (Fin N))).PairwiseDisjoint EU := by
      intro U1 hU1 U2 hU2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro s hs1 hs2
      refine Sym2.inductionOn s ?_ hs1 hs2
      intro a b h1 h2
      have ha1 : a ∈ U1 := (Finset.mem_filter.mp h1).2 a (Sym2.mem_mk_left a b)
      have ha2 : a ∈ U2 := (Finset.mem_filter.mp h2).2 a (Sym2.mem_mk_left a b)
      obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp hU1
      obtain ⟨r2, _, rfl⟩ := Finset.mem_image.mp hU2
      exact hne ((hcls_eq a r1 ha1).symm.trans (hcls_eq a r2 ha2))
    have := congrArg Finset.card hbi
    rw [Finset.card_biUnion hdisj] at this
    exact this.symm
  have hsumM : ∑ U ∈ Uset, (MU U).card = M.card := by
    have hbi : M = Uset.biUnion MU := by
      ext p
      simp only [Finset.mem_biUnion, MU, Finset.mem_filter]
      constructor
      · intro hp; exact ⟨cls p.1, Finset.mem_image_of_mem _ (Finset.mem_univ p.1), hp, hcls_mem p.1⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    have hdisj : (Uset : Set (Finset (Fin N))).PairwiseDisjoint MU := by
      intro U1 hU1 U2 hU2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      have ha1 : p.1 ∈ U1 := (Finset.mem_filter.mp hp1).2
      have ha2 : p.1 ∈ U2 := (Finset.mem_filter.mp hp2).2
      obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp hU1
      obtain ⟨r2, _, rfl⟩ := Finset.mem_image.mp hU2
      exact hne ((hcls_eq p.1 r1 ha1).symm.trans (hcls_eq p.1 r2 ha2))
    have := congrArg Finset.card hbi
    rw [Finset.card_biUnion hdisj] at this
    exact this.symm
  have hsumL : ∑ U ∈ Uset, (LU U).length ≤ L.length := filter_sum_le_length L (fun e => clsFn e.1) Uset
  have hsumT : ∑ U ∈ Uset, (TU U).length ≤ T.length := filter_sum_le_length T clsFn Uset
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsumV, hsumE, hsumM,
    ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  omega

theorem forest_double_lower (hLone : LoneTreeStatement)
    (n : ℕ) (adj : Fin n → Fin n → Bool)
    (hs : ∀ a b, adj a b = adj b a) (hl : ∀ a, adj a a = false)
    (hf : ∀ S : Finset (Fin n), S.Nonempty →
      ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, adj v a = true → adj v b = true → a = b)
    (s : ℕ) (hrep : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => adj u v) s) :
    ∃ T : Finset (Fin n), (∀ a b, adj a b = true → a ∈ T ∨ b ∈ T) ∧
      (Finset.univ.filter (fun a : Fin n => ∃ b, adj a b = true)).card +
      (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card +
      T.card ≤ s + 1 := by
  classical
  let Mact := Finset.univ.filter (fun a : Fin n => ∃ b, adj a b = true)
  by_cases hm : Mact.card = 0
  · refine ⟨∅, ?_, ?_⟩
    · intro a b hab
      have ha : a ∈ Mact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hab⟩
      have := Finset.card_pos.mpr ⟨a, ha⟩
      omega
    · have hE0 : (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨a, b⟩ _ ⟨_, hab⟩
        have ha : a ∈ Mact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hab⟩
        have := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      rw [hm, hE0]; simp
  · let m := Mact.card
    let eqv : Fin m ≃ Mact := (Fintype.equivFinOfCardEq (by simp [m])).symm
    let emb : Fin m → Fin n := fun i => (eqv i).val
    have hemb_inj : Function.Injective emb := fun i j h => eqv.injective (Subtype.ext h)
    have hemb_mem : ∀ i, emb i ∈ Mact := fun i => (eqv i).property
    let adj' : Fin m → Fin m → Bool := fun i j => adj (emb i) (emb j)
    let G' := rwGraph adj' (fun i j => hs (emb i) (emb j)) (fun i => hl (emb i))
    have hfG' : Forest G' := fun S hS => by
      obtain ⟨v, hv, hleaf⟩ := hf (S.image emb) (Finset.image_nonempty.mpr hS)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨i, hi, fun a ha b hb hia hib =>
        hemb_inj (hleaf _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) hia hib)⟩
    have hactG' : ∀ i : Fin m, ∃ j : Fin m, G'.Adj i j := by
      intro i
      obtain ⟨b, hb⟩ := (Finset.mem_filter.mp (hemb_mem i)).2
      have hbM : b ∈ Mact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, emb i, by rw [hs]; exact hb⟩
      let j := eqv.symm ⟨b, hbM⟩
      have hj : emb j = b := congrArg Subtype.val (eqv.apply_symm_apply ⟨b, hbM⟩)
      exact ⟨j, by show adj (emb i) (emb j) = true; rw [hj]; exact hb⟩
    have hEcard : G'.edgeFinset.card =
        (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card := by
      rw [← rwCard adj hs hl]
      refine Finset.card_bij (fun s _ => s.map emb) ?_ ?_ ?_
      · intro s hs'
        refine Sym2.inductionOn s ?_ hs'
        intro i j hij
        rw [SimpleGraph.mem_edgeFinset] at hij ⊢; exact hij
      · intro s1 _ s2 _ h; exact Sym2.map.injective hemb_inj h
      · intro s hs'
        refine Sym2.inductionOn s ?_ hs'
        intro u v huv
        rw [SimpleGraph.mem_edgeFinset] at huv
        have huM : u ∈ Mact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, huv⟩
        have hvM : v ∈ Mact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, by rw [hs]; exact huv⟩
        let i := eqv.symm ⟨u, huM⟩
        let j := eqv.symm ⟨v, hvM⟩
        have hi : emb i = u := congrArg Subtype.val (eqv.apply_symm_apply ⟨u, huM⟩)
        have hj : emb j = v := congrArg Subtype.val (eqv.apply_symm_apply ⟨v, hvM⟩)
        refine ⟨s(i, j), ?_, by simp [hi, hj]⟩
        rw [SimpleGraph.mem_edgeFinset]; show adj (emb i) (emb j) = true; rw [hi, hj]; exact huv
    obtain ⟨C, hCm, hCs, hCrep⟩ := restrict_rep adj emb hemb_inj hrep
    obtain ⟨MG, TG, hMG_adj, hMG_ap, hTG_cov, hTG_le⟩ := matched_cover G' hfG'
    let T : Finset (Fin n) := TG.image emb
    have hT_cov : ∀ a b, adj a b = true → a ∈ T ∨ b ∈ T := by
      intro a b hab
      have haM : a ∈ Mact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hab⟩
      have hbM : b ∈ Mact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, by rw [hs]; exact hab⟩
      let i := eqv.symm ⟨a, haM⟩
      let j := eqv.symm ⟨b, hbM⟩
      have hi : emb i = a := congrArg Subtype.val (eqv.apply_symm_apply ⟨a, haM⟩)
      have hj : emb j = b := congrArg Subtype.val (eqv.apply_symm_apply ⟨b, hbM⟩)
      have hij : G'.Adj i j := by show adj (emb i) (emb j) = true; rw [hi, hj]; exact hab
      rcases hTG_cov i j hij with h | h
      · exact Or.inl (hi ▸ Finset.mem_image_of_mem emb h)
      · exact Or.inr (hj ▸ Finset.mem_image_of_mem emb h)
    have hT_card : T.card = TG.card := Finset.card_image_of_injective TG hemb_inj
    have hMG_cov_comp : ∀ u : Fin m, ∃ p ∈ MG, GReach G' u p.1 := by
      intro u
      by_contra hno
      obtain ⟨v, huv⟩ := hactG' u
      have hdisj : ∀ p ∈ MG, Apart (u, v) p := by
        intro p hp
        have h1 : u ≠ p.1 := fun h => hno ⟨p, hp, h ▸ Relation.ReflTransGen.refl⟩
        have h2 : u ≠ p.2 := fun h => hno ⟨p, hp, h ▸ Relation.ReflTransGen.single (hMG_adj p hp).symm⟩
        have h3 : v ≠ p.1 := fun h => hno ⟨p, hp, h ▸ Relation.ReflTransGen.single huv⟩
        have h4 : v ≠ p.2 := fun h => hno ⟨p, hp,
          (Relation.ReflTransGen.single huv).tail (h ▸ (hMG_adj p hp).symm)⟩
        exact ⟨h1, h2, h3, h4⟩
      have hnotmem : (u, v) ∉ MG := fun h => (hdisj _ h).1 rfl
      let M2 := insert (u, v) MG
      have hM2_adj : ∀ p ∈ M2, G'.Adj p.1 p.2 := by
        intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp
        · exact huv
        · exact hMG_adj p hp
      have hM2_ap : ∀ p ∈ M2, ∀ q ∈ M2, p ≠ q → Apart p q := by
        intro p hp q hq hne
        rcases Finset.mem_insert.mp hp with rfl | hp <;> rcases Finset.mem_insert.mp hq with rfl | hq
        · exact (hne rfl).elim
        · exact hdisj q hq
        · have h := hdisj p hp; exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
        · exact hMG_ap p hp q hq hne
      let pickV (p : Fin m × Fin m) : Fin m := if p.1 ∈ TG then p.1 else p.2
      have hle : M2.card ≤ TG.card := by
        apply Finset.card_le_card_of_injOn pickV
        · intro p hp
          rcases hTG_cov p.1 p.2 (hM2_adj p hp) with h | h
          · simp [pickV, h]
          · by_cases h1 : p.1 ∈ TG <;> simp [pickV, h1, h]
        · intro p hp q hq heq
          by_contra hne
          have hap := hM2_ap p hp q hq hne
          unfold pickV at heq
          split_ifs at heq
          · exact hap.1 heq
          · exact hap.2.1 heq
          · exact hap.2.2.1 heq
          · exact hap.2.2.2 heq
      rw [Finset.card_insert_of_notMem hnotmem] at hle
      omega
    let H := doubleGraph G'
    let leftE (i : Fin m) : Fin (m + m) := ⟨i.val, by omega⟩
    let rightE (i : Fin m) : Fin (m + m) := ⟨m + i.val, by omega⟩
    let MH : Finset (Fin (m + m) × Fin (m + m)) :=
      MG.image (fun p => (leftE p.1, rightE p.2)) ∪
      MG.image (fun p => (leftE p.2, rightE p.1))
    have hMH_card : MH.card = 2 * MG.card := by
      have hdisj : Disjoint (MG.image fun p => (leftE p.1, rightE p.2))
          (MG.image fun p => (leftE p.2, rightE p.1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hx2
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        have hpq1 : q.2 = p.1 := Fin.ext (by simpa [leftE] using congrArg Fin.val h1)
        by_cases hpq : p = q
        · subst hpq; exact G'.irrefl (hpq1 ▸ hMG_adj p hp)
        · exact (hMG_ap p hp q hq hpq).2.1 hpq1.symm
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a b h => by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact Prod.ext (Fin.ext (by simpa [leftE] using congrArg Fin.val h1))
            (Fin.ext (by have := congrArg Fin.val h2; simp [rightE] at this; omega))),
        Finset.card_image_of_injective _ (fun a b h => by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact Prod.ext (Fin.ext (by have := congrArg Fin.val h2; simp [rightE] at this; omega))
            (Fin.ext (by simpa [leftE] using congrArg Fin.val h1)))]
      omega
    have hMH_ok : ∀ p ∈ MH, sideDC m p.1 = false ∧ sideDC m p.2 = true ∧ H.Adj p.1 p.2 := by
      intro x hx
      have hsL : ∀ i : Fin m, sideDC m (leftE i) = false := fun i => by simp [sideDC, leftE, i.isLt]
      have hsR : ∀ i : Fin m, sideDC m (rightE i) = true := fun i => by simp [sideDC, rightE]
      rcases Finset.mem_union.mp hx with hx | hx <;>
        (obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx;
         refine ⟨hsL _, hsR _, by rw [hsL _, hsR _]; decide, ?_⟩)
      · have h1 : projDC m (leftE p.1) = p.1 := by apply Fin.ext; simp [projDC, leftE, p.1.isLt]
        have h2 : projDC m (rightE p.2) = p.2 := by apply Fin.ext; simp [projDC, rightE]
        rw [h1, h2]; exact hMG_adj p hp
      · have h1 : projDC m (leftE p.2) = p.2 := by apply Fin.ext; simp [projDC, leftE, p.2.isLt]
        have h2 : projDC m (rightE p.1) = p.1 := by apply Fin.ext; simp [projDC, rightE]
        rw [h1, h2]; exact (hMG_adj p hp).symm
    have hMH_ap : ∀ p ∈ MH, ∀ q ∈ MH, p ≠ q → Apart p q := by
      intro x hx y hy hne
      have hlr : ∀ a b : Fin m, leftE a ≠ rightE b := fun a b h => by
        have := congrArg Fin.val h; simp [leftE, rightE] at this; have := a.isLt; omega
      have linj : Function.Injective leftE := fun a b h => Fin.ext (by simpa [leftE] using congrArg Fin.val h)
      have rinj : Function.Injective rightE := fun a b h => Fin.ext (by
        have := congrArg Fin.val h; simp [rightE] at this; omega)
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy <;>
        (obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx;
         obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy)
      · have hpq : p ≠ q := fun h => hne (h ▸ rfl)
        have hap := hMG_ap p hp q hq hpq
        exact ⟨fun h => hap.1 (linj h), hlr _ _, (hlr _ _).symm, fun h => hap.2.2.2 (rinj h)⟩
      · by_cases hpq : p = q
        · subst hpq
          exact ⟨fun h => G'.irrefl (linj h ▸ hMG_adj p hp), hlr _ _, (hlr _ _).symm,
            fun h => G'.irrefl ((rinj h).symm ▸ hMG_adj p hp)⟩
        · have hap := hMG_ap p hp q hq hpq
          exact ⟨fun h => hap.2.1 (linj h), hlr _ _, (hlr _ _).symm, fun h => hap.2.2.1 (rinj h)⟩
      · by_cases hpq : p = q
        · subst hpq
          exact ⟨fun h => G'.irrefl ((linj h).symm ▸ hMG_adj p hp), hlr _ _, (hlr _ _).symm,
            fun h => G'.irrefl (rinj h ▸ hMG_adj p hp)⟩
        · have hap := hMG_ap p hp q hq hpq
          exact ⟨fun h => hap.2.2.1 (linj h), hlr _ _, (hlr _ _).symm, fun h => hap.2.1 (rinj h)⟩
      · have hpq : p ≠ q := fun h => hne (h ▸ rfl)
        have hap := hMG_ap p hp q hq hpq
        exact ⟨fun h => hap.2.2.2 (linj h), hlr _ _, (hlr _ _).symm, fun h => hap.1 (rinj h)⟩
    have hMH_cov : ∀ v : Fin (m + m), ∃ q ∈ MH, GReach H v q.1 := by
      intro v
      obtain ⟨p, hpM, hreach⟩ := hMG_cov_comp (projDC m v)
      have hlift : ∀ {a b : Fin m}, GReach G' a b →
          ∀ x : Fin (m + m), projDC m x = a →
            ∃ y : Fin (m + m), projDC m y = b ∧ GReach H x y := by
        intro a b h
        induction h with
        | refl => intro x hx; exact ⟨x, hx, Relation.ReflTransGen.refl⟩
        | @tail b c _ step ih =>
          intro x hx
          obtain ⟨y, hy, hxy⟩ := ih x hx
          by_cases hsy : y.val < m
          · refine ⟨rightE c, by apply Fin.ext; simp [projDC, rightE], hxy.tail ?_⟩
            refine ⟨by simp [sideDC, rightE, hsy], ?_⟩
            have hc : projDC m (rightE c) = c := by apply Fin.ext; simp [projDC, rightE]
            rw [hy, hc]; exact step
          · refine ⟨leftE c, by apply Fin.ext; simp [projDC, leftE, c.isLt], hxy.tail ?_⟩
            refine ⟨by
              have h1 : sideDC m y = true := by simp [sideDC]; omega
              have h2 : sideDC m (leftE c) = false := by simp [sideDC, leftE, c.isLt]
              rw [h1, h2]; decide, ?_⟩
            have hc : projDC m (leftE c) = c := by apply Fin.ext; simp [projDC, leftE, c.isLt]
            rw [hy, hc]; exact step
      obtain ⟨y, hy, hvy⟩ := hlift hreach v rfl
      by_cases hsy : y.val < m
      · have hyl : y = leftE p.1 := by
          apply Fin.ext; have := congrArg Fin.val hy; simp [projDC, hsy, leftE] at this ⊢; exact this
        exact ⟨(leftE p.1, rightE p.2),
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpM), hyl ▸ hvy⟩
      · have hyr : y = rightE p.1 := by
          apply Fin.ext; have := congrArg Fin.val hy; simp [projDC, hsy, rightE] at this ⊢; omega
        have hstep : H.Adj (rightE p.1) (leftE p.2) := by
          refine ⟨by simp [sideDC, leftE, rightE, p.2.isLt], ?_⟩
          have h1 : projDC m (rightE p.1) = p.1 := by apply Fin.ext; simp [projDC, rightE]
          have h2 : projDC m (leftE p.2) = p.2 := by apply Fin.ext; simp [projDC, leftE, p.2.isLt]
          rw [h1, h2]; exact (hMG_adj p hpM)
        exact ⟨(leftE p.2, rightE p.1),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpM), (hyr ▸ hvy).tail hstep⟩
    have hactH : ∀ v : Fin (m + m), ∃ w, H.Adj v w := by
      intro v
      obtain ⟨b, hb⟩ := hactG' (projDC m v)
      by_cases hv : v.val < m
      · refine ⟨rightE b, by simp [sideDC, rightE, hv], ?_⟩
        have h2 : projDC m (rightE b) = b := by apply Fin.ext; simp [projDC, rightE]
        rw [h2]; exact hb
      · refine ⟨leftE b, by
          have h1 : sideDC m v = true := by simp [sideDC]; omega
          have h2 : sideDC m (leftE b) = false := by simp [sideDC, leftE, b.isLt]
          rw [h1, h2]; decide, ?_⟩
        have h2 : projDC m (leftE b) = b := by apply Fin.ext; simp [projDC, leftE, b.isLt]
        rw [h2]; exact hb
    let f := W C (m + m) C.output
    have hptf : BipPT (sideDC m) H.Adj f :=
      doubleGraph_rep_bipPT G' C hCm (fun u v => by
        rw [hCrep u v]; symm; exact rwDecide adj' _ _ u v)
    obtain ⟨B, hBV, hBlen, hBAll⟩ := prog C hCm (m + m) C.gates.length le_rfl
    have hsrc : Src B f := by
      change Src B (W C (m + m) C.output)
      by_cases h1 : C.output < m + m
      · exact Or.inl (Or.inr ⟨_, W_input _ _ _ h1⟩)
      by_cases h2 : (m + m) + C.gates.length ≤ C.output
      · exact Or.inl (Or.inl ⟨_, W_big _ _ _ h2⟩)
      have eq : (m + m) + (C.output - (m + m)) = C.output := by omega
      exact Or.inr (eq ▸ hBAll (C.output - (m + m)) (by omega))
    obtain ⟨L, TL, hLr, hLb, hLbd, hLbest⟩ := best_bundle (B := B) ⟨hBV, hsrc⟩
    have hmain := wire_component_bound hLone (sideDC m) H (doubleGraph_forest hfG')
      (fun _ _ h => h.1) hactH MH hMH_ok hMH_ap hMH_cov hLr hLb hLbd hLbest hptf
      (wire_dep C (m + m) C.output)
    rw [doubleGraph_edgeCard G', hMH_card] at hmain
    have hCs' : C.gates.length ≤ s := hCs
    refine ⟨T, hT_cov, ?_⟩
    change m + _ + T.card ≤ s + 1
    rw [← hEcard, hT_card]
    omega

structure TightLone where
  N : ℕ
  s0 : ℕ
  k : ℕ
  side : Fin N → Bool
  K : SimpleGraph (Fin N)
  hf : Forest K
  hbip : ∀ u v, K.Adj u v → side u ≠ side v
  h2N : 2 ≤ N
  hconn : ∀ u v : Fin N, GReach K u v
  M : Finset (Fin N × Fin N)
  hk1 : 1 ≤ k
  hMcard : M.card = 2 * k
  hMok : ∀ p ∈ M, side p.1 = false ∧ side p.2 = true ∧ K.Adj p.1 p.2
  hMap : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Apart p q
  f : Fn
  L : List Ent
  T : List Fn
  Q : Finset Fn
  hr : Red L
  hb : Bundle f L T
  hptf : BipPT side K.Adj f
  hmin : ∀ (f' : Fn) (L' : List Ent) (T' : List Fn),
    Red L' → Bundle f' L' T' → BipPT side K.Adj f' →
    s0 ≤ L'.length + T'.length ∧ (L'.length + T'.length = s0 → L.length ≤ L'.length)
  hQ : ∀ u, u ∈ Q ↔ Credit L u
  hs0_eq : s0 = N - 1 + k
  hLT_eq : L.length + T.length = s0
  hL_eq : L.length = N - 1 + Q.card
  hQT_eq : Q.card + T.length = k
  hT_nodup : T.Nodup
  hL_wc : ∀ e ∈ L, WireComp L e.1 (Proj 0)
  hQ_wc : ∀ u ∈ Q, WireComp L u (Proj 0)
  hT_wc : ∀ t ∈ T, WireComp L t (Proj 0)
  hno_unused : ∀ e ∈ L, ∀ i : ℕ, Reads e (Proj i) → i < N
  hbest : Best f s0 L

theorem min_bip_bundle {N : ℕ} {side : Fin N → Bool} {K : SimpleGraph (Fin N)}
    (f0 : Fn) (B0 : List Ent) (hsol : Sol f0 B0) (hpt0 : BipPT side K.Adj f0) :
    ∃ (f : Fn) (L : List Ent) (T : List Fn),
      Red L ∧ Bundle f L T ∧ BipPT side K.Adj f ∧
      L.length + T.length ≤ B0.length + 1 ∧
      ∀ (f' : Fn) (L' : List Ent) (T' : List Fn),
        Red L' → Bundle f' L' T' → BipPT side K.Adj f' →
        L.length + T.length ≤ L'.length + T'.length ∧
        (L'.length + T'.length = L.length + T.length → L.length ≤ L'.length) := by
  classical
  let P1 (m : ℕ) : Prop :=
    ∃ (f : Fn) (L : List Ent) (T : List Fn),
      Red L ∧ Bundle f L T ∧ BipPT side K.Adj f ∧ L.length + T.length = m
  have hex1 : ∃ m, P1 m := by
    obtain ⟨L, T, hr, hb, _, _⟩ := best_bundle hsol
    exact ⟨L.length + T.length, f0, L, T, hr, hb, hpt0, rfl⟩
  let s0 := Nat.find hex1
  have hs0_le : s0 ≤ B0.length + 1 := by
    obtain ⟨L, T, hr, hb, hbd, _⟩ := best_bundle hsol
    exact (Nat.find_min' hex1 ⟨f0, L, T, hr, hb, hpt0, rfl⟩).trans hbd
  let P2 (l : ℕ) : Prop :=
    ∃ (f : Fn) (L : List Ent) (T : List Fn),
      Red L ∧ Bundle f L T ∧ BipPT side K.Adj f ∧
      L.length + T.length = s0 ∧ L.length = l
  have hex2 : ∃ l, P2 l := by
    obtain ⟨f, L, T, hr, hb, hpt, hlen⟩ := Nat.find_spec hex1
    exact ⟨L.length, f, L, T, hr, hb, hpt, hlen, rfl⟩
  obtain ⟨f, L, T, hr, hb, hpt, hlen, hllen⟩ := Nat.find_spec hex2
  refine ⟨f, L, T, hr, hb, hpt, by omega, ?_⟩
  intro f' L' T' hr' hb' hpt'
  have h1 : s0 ≤ L'.length + T'.length :=
    Nat.find_min' hex1 ⟨f', L', T', hr', hb', hpt', rfl⟩
  refine ⟨by omega, fun heq => ?_⟩
  have h2 : Nat.find hex2 ≤ L'.length :=
    Nat.find_min' hex2 ⟨f', L', T', hr', hb', hpt', by omega, rfl⟩
  omega

theorem mk_tight_lone {s N k : ℕ} {side : Fin N → Bool} {K : SimpleGraph (Fin N)}
    (hf : Forest K) (hbip : ∀ u v, K.Adj u v → side u ≠ side v)
    (h2N : 2 ≤ N) (hconn : ∀ u v : Fin N, GReach K u v)
    (M : Finset (Fin N × Fin N)) (hk1 : 1 ≤ k) (hMcard : M.card = 2 * k)
    (hMok : ∀ p ∈ M, side p.1 = false ∧ side p.2 = true ∧ K.Adj p.1 p.2)
    (hMap : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Apart p q)
    (C : Circuit) (hCm : Monotone2 C) (hCs : C.size ≤ s)
    (hCpt : BipPT side K.Adj (W C N C.output)) (hs_lt : s < N - 1 + k) :
    ∃ tl : TightLone, tl.s0 = N - 1 + k := by
  classical
  obtain ⟨B, hBV, hBlen, hBAll⟩ := prog C hCm N C.gates.length le_rfl
  have hsrc : Src B (W C N C.output) := by
    by_cases h1 : C.output < N
    · exact Or.inl (Or.inr ⟨_, W_input _ _ _ h1⟩)
    by_cases h2 : N + C.gates.length ≤ C.output
    · exact Or.inl (Or.inl ⟨_, W_big _ _ _ h2⟩)
    have eq : N + (C.output - N) = C.output := by omega
    exact Or.inr (eq ▸ hBAll (C.output - N) (by omega))
  obtain ⟨f, L, T, hr, hb, hptf, hLTle, hmin⟩ :=
    min_bip_bundle (W C N C.output) B ⟨hBV, hsrc⟩ hCpt
  let s0 := L.length + T.length
  have hbest : Best f s0 L := by
    intro L' T' hb' hbd'
    obtain ⟨L'', hr'', hll'', cov, _⟩ := pruneE L' hb'.1
    have hb'' : Bundle f L'' T' := by
      refine ⟨hr''.1, fun t ht => ?_, hb'.2.2⟩
      rcases hb'.2.1 t ht with h | ⟨d, hd, rfl⟩
      · exact Or.inl h
      · exact cov _ hd
    have hm := hmin f L'' T' hr'' hb'' hptf
    have h1 : s0 ≤ L''.length + T'.length := hm.1
    have heq : L''.length + T'.length = s0 := by omega
    have h2 : L.length ≤ L''.length := hm.2 heq
    omega
  have hadj_wc : ∀ a b : Fin N, K.Adj a b → WireComp L (Proj a.val) (Proj b.val) := by
    intro a b hab
    obtain ⟨t, ht, on⟩ := bip_bundle_term hb hptf (hbip a b hab) hab
    have hconn' (x y : Fin N) (hon : t (pr x.val y.val) = true) : WireComp L (Proj x.val) t := by
      have diff : t (pt y.val) ≠ t (pr x.val y.val) := by
        rw [bip_term_off hb hptf ht y, hon]; decide
      exact wireComp_of_reaches (reaches_input hb.1 (hb.2.1 t ht) (pair_away x.val y.val) diff)
    exact Relation.EqvGen.trans _ _ _ (hconn' a b on)
      (Relation.EqvGen.symm _ _ (hconn' b a (pair_comm _ _ ▸ on)))
  have hreach_wc : ∀ a b : Fin N, GReach K a b → WireComp L (Proj a.val) (Proj b.val) := by
    intro a b h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ step ih => exact Relation.EqvGen.trans _ _ _ ih (hadj_wc _ _ step)
  have hfin_wc : ∀ a : Fin N, WireComp L (Proj a.val) (Proj 0) := fun a =>
    hreach_wc a ⟨0, by omega⟩ (hconn a ⟨0, by omega⟩)
  obtain ⟨Q, hQ⟩ := credit_finite L
  let LU := L.filter fun e => WireComp L e.1 (Proj 0)
  let TU := T.filter fun t => WireComp L t (Proj 0)
  let QU := Q.filter fun u => WireComp L u (Proj 0)
  have hQU_cred : ∀ u ∈ QU, Credit LU u := by
    intro u hu
    obtain ⟨huQ, huW⟩ := Finset.mem_filter.mp hu
    obtain ⟨d, hd, e, he, hne, rd, re, t, pd, pe⟩ := (hQ u).mp huQ
    have hwc_of_link : ∀ x y, Link L x y → WireComp L x (Proj 0) →
        Link LU x y ∧ WireComp L y (Proj 0) := by
      intro x y ⟨g, hg, rg, heq⟩ hx
      subst heq
      have hy : WireComp L g.1 (Proj 0) :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨g, hg, rg, rfl⟩)) hx
      exact ⟨⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true hy⟩, rg, rfl⟩, hy⟩
    have hreach_in : ∀ x y, Reaches L x y → WireComp L x (Proj 0) → Reaches LU x y := by
      intro x y hxy hx
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail hxz step ih =>
        have hz : WireComp L _ (Proj 0) :=
          Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (wireComp_of_reaches hxz)) hx
        exact ih.tail (hwc_of_link _ _ step hz).1
    have hdW : WireComp L d.1 (Proj 0) :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨d, hd, rd, rfl⟩)) huW
    have heW : WireComp L e.1 (Proj 0) :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e, he, re, rfl⟩)) huW
    exact ⟨d, List.mem_filter.mpr ⟨hd, decide_eq_true hdW⟩,
      e, List.mem_filter.mpr ⟨he, decide_eq_true heW⟩, hne, rd, re, t,
      hreach_in _ _ pd hdW, hreach_in _ _ pe heW⟩
  have hrank : N - 1 + QU.card ≤ LU.length := by
    have h := wireComp_rank_bound hr (Proj 0) (Finset.univ : Finset (Fin N))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun v _ => hfin_wc v) QU hQU_cred
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  let pick (p : Fin N × Fin N) : (Fn ⊕ Fn) × Bool :=
    if h : side p.1 = false ∧ side p.2 = true ∧ K.Adj p.1 p.2 then
      (bip_get_charge hb (le_refl s0) hbest hptf p h.1 h.2.1 h.2.2).choose
    else (.inl Zero, false)
  have hclaim (p : Fin N × Fin N) (hp : p ∈ M) : BipCharge L T p (pick p) := by
    have hok := hMok p hp
    simpa [pick, hok] using
      (bip_get_charge hb (le_refl s0) hbest hptf p hok.1 hok.2.1 hok.2.2).choose_spec
  have hinto (p : Fin N × Fin N) (hp : p ∈ M) :
      pick p ∈ (QU.disjSum TU.toFinset) ×ˢ (Finset.univ : Finset Bool) := by
    have hok := hMok p hp
    have hp1W : WireComp L (Proj p.1.val) (Proj 0) := hfin_wc p.1
    have hp2W : WireComp L (Proj p.2.val) (Proj 0) := hfin_wc p.2
    have c := hclaim p hp
    simp only [Finset.mem_product, Finset.mem_univ, and_true]
    rcases hh : pick p with ⟨u | t, b⟩
    · rw [hh] at c
      have hwc_u : WireComp L u (Proj 0) ∧ Credit L u := by
        cases b
        · obtain ⟨t, ht, on, fork⟩ := c
          have hcr := fork_credit fork
          have hpt : WireComp L (Proj p.1.val) t := by
            have diff : t (pt p.2.val) ≠ t (pr p.1.val p.2.val) := by
              rw [bip_term_off hb hptf ht p.2, on]; decide
            exact wireComp_of_reaches (reaches_input hb.1 (hb.2.1 t ht) (pair_away p.1.val p.2.val) diff)
          obtain ⟨_, _, _, _, d, hd, _, _, _, rd, _⟩ := fork
          obtain ⟨hdL, hdt⟩ := cone_mem.mp hd
          have hut : WireComp L u t :=
            Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨d, hdL, rd, rfl⟩) (wireComp_of_reaches hdt)
          exact ⟨Relation.EqvGen.trans _ _ _ hut
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hpt) hp1W), hcr⟩
        · obtain ⟨t, ht, on, fork⟩ := c
          have hcr := fork_credit fork
          have hpt : WireComp L (Proj p.2.val) t := by
            have diff : t (pt p.1.val) ≠ t (pr p.2.val p.1.val) := by
              rw [bip_term_off hb hptf ht p.1, pair_comm, on]; decide
            exact wireComp_of_reaches (reaches_input hb.1 (hb.2.1 t ht) (pair_away p.2.val p.1.val) diff)
          obtain ⟨_, _, _, _, d, hd, _, _, _, rd, _⟩ := fork
          obtain ⟨hdL, hdt⟩ := cone_mem.mp hd
          have hut : WireComp L u t :=
            Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨d, hdL, rd, rfl⟩) (wireComp_of_reaches hdt)
          exact ⟨Relation.EqvGen.trans _ _ _ hut
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hpt) hp2W), hcr⟩
      exact Finset.mem_disjSum.mpr (Or.inl ⟨u, Finset.mem_filter.mpr ⟨(hQ u).mpr hwc_u.2, hwc_u.1⟩, rfl⟩)
    · rw [hh] at c
      have hwc_t : t ∈ T ∧ WireComp L t (Proj 0) := by
        cases b
        · obtain ⟨ht, w, hw, ew, op, ha, hb'⟩ := c
          have hon : t (pr p.1.val p.2.val) = true := by
            rw [← ew, ent_eq hb.1 hw]
            have left := src_mono hb.1 (source_operand hb.1 hw (Or.inl rfl : Reads w w.2.1))
            have right := src_mono hb.1 (source_operand hb.1 hw (Or.inr rfl : Reads w w.2.2.1))
            simp [bop, op, pair_mono_left left _ _ ha, pair_mono_right right _ _ hb']
          have diff : t (pt p.2.val) ≠ t (pr p.1.val p.2.val) := by
            rw [bip_term_off hb hptf ht p.2, hon]; decide
          have hpt := wireComp_of_reaches (reaches_input hb.1 (hb.2.1 t ht) (pair_away p.1.val p.2.val) diff)
          exact ⟨ht, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hpt) hp1W⟩
        · obtain ⟨ht, w, hw, ew, op, hb', ha⟩ := c
          have hon : t (pr p.1.val p.2.val) = true := by
            rw [← ew, ent_eq hb.1 hw]
            have left := src_mono hb.1 (source_operand hb.1 hw (Or.inl rfl : Reads w w.2.1))
            have right := src_mono hb.1 (source_operand hb.1 hw (Or.inr rfl : Reads w w.2.2.1))
            simp [bop, op, pair_mono_right left _ _ hb', pair_mono_left right _ _ ha]
          have diff : t (pt p.2.val) ≠ t (pr p.1.val p.2.val) := by
            rw [bip_term_off hb hptf ht p.2, hon]; decide
          have hpt := wireComp_of_reaches (reaches_input hb.1 (hb.2.1 t ht) (pair_away p.1.val p.2.val) diff)
          exact ⟨ht, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hpt) hp1W⟩
      exact Finset.mem_disjSum.mpr (Or.inr ⟨t, List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨hwc_t.1, decide_eq_true hwc_t.2⟩), rfl⟩)
  have hinj : Set.InjOn pick M := by
    intro a ha b hb' heq
    by_contra hne
    have hokA := hMok a ha
    have hokB := hMok b hb'
    have cb := hclaim b hb'
    rw [← heq] at cb
    exact bip_different_charges hf hr hb hptf hokA.1 hokA.2.1 hokA.2.2
      hokB.1 hokB.2.1 hokB.2.2 (hMap a ha b hb' hne) _ (hclaim a ha) cb
  have hmatch := Finset.card_le_card_of_injOn pick hinto hinj
  rw [Finset.card_product, Finset.card_disjSum, Finset.card_univ, Fintype.card_bool, hMcard] at hmatch
  have hLU_le : LU.length ≤ L.length := List.length_filter_le _ _
  have hTU_le : TU.length ≤ T.length := List.length_filter_le _ _
  have hTU_card_le : TU.toFinset.card ≤ TU.length := List.toFinset_card_le TU
  have hQU_le : QU.card ≤ Q.card := Finset.card_filter_le _ _
  have hs0_le : s0 ≤ N - 1 + k := by
    have : C.gates.length ≤ s := hCs
    omega
  have hLU_eq_len : LU.length = L.length := by omega
  have hTU_eq_len : TU.length = T.length := by omega
  have hTU_card_eq : TU.toFinset.card = TU.length := by omega
  have hL_wc : ∀ e ∈ L, WireComp L e.1 (Proj 0) := by
    have hfilt : LU = L := List.filter_eq_self.mpr (by
      intro e he
      by_contra hne
      have hlt : LU.length < L.length := by
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨e, he, by simpa using hne⟩
      omega)
    intro e he
    exact of_decide_eq_true ((List.filter_eq_self.mp hfilt) e he)
  have hT_wc : ∀ t ∈ T, WireComp L t (Proj 0) := by
    have hfilt : TU = T := List.filter_eq_self.mpr (by
      intro t ht
      by_contra hne
      have hlt : TU.length < T.length := by
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨t, ht, by simpa using hne⟩
      omega)
    intro t ht
    exact of_decide_eq_true ((List.filter_eq_self.mp hfilt) t ht)
  have hQ_wc : ∀ u ∈ Q, WireComp L u (Proj 0) := by
    intro u hu
    obtain ⟨d, hd, _, _, _, rd, _, _⟩ := (hQ u).mp hu
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨d, hd, rd, rfl⟩) (hL_wc d hd)
  have hQU_eq : QU = Q := by
    ext u; simp only [QU, Finset.mem_filter]; exact ⟨And.left, fun hu => ⟨hu, hQ_wc u hu⟩⟩
  have hQU_card : QU.card = Q.card := congrArg Finset.card hQU_eq
  have hT_nodup : T.Nodup := by
    have hTU_eq : TU = T := List.filter_eq_self.mpr (fun t ht => decide_eq_true (hT_wc t ht))
    rw [hTU_eq] at hTU_card_eq
    have go : ∀ l : List Fn, l.toFinset.card = l.length → l.Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a l ih =>
        intro h
        by_cases ha : a ∈ l
        · have h1 : (a :: l).toFinset = l.toFinset := by
            ext x; simp only [List.mem_toFinset, List.mem_cons]; exact ⟨fun hx => hx.elim (· ▸ ha) id, Or.inr⟩
          have h2 := List.toFinset_card_le l
          rw [h1] at h; simp only [List.length_cons] at h; omega
        · have h1 : (a :: l).toFinset.card = l.toFinset.card + 1 := by
            rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using ha)]
          simp only [List.length_cons] at h
          exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩
    exact go T hTU_card_eq
  have hno_unused : ∀ e ∈ L, ∀ i : ℕ, Reads e (Proj i) → i < N := by
    intro e he i hri
    by_contra hge
    obtain ⟨M', vm, _, _, strict, spec⟩ :=
      mask_down (Proj i) [] (Or.inl (Or.inr ⟨i, rfl⟩)) L (by simpa using hb.1)
    have hlt : M'.length < L.length := by simpa using strict ⟨e, he, hri⟩
    let g (t : Fn) := if h : Src L t then (spec t (by simpa using h)).choose else Zero
    have gspec (t : Fn) (ht : t ∈ T) : Src M' (g t) ∧ Masked (Proj i) t (g t) := by
      have hs := hb.2.1 t ht
      simpa [g, hs] using (spec t (by simpa using hs)).choose_spec
    let U := T.map g
    let f' : Fn := fun y => decide (∃ u ∈ U, u y = true)
    have hU_src : ∀ u ∈ U, Src M' u := fun u hu => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu; exact (gspec t ht).1
    obtain ⟨M'', hr'', hM''le, cov, _⟩ := pruneE M' vm
    have hb'' : Bundle f' M'' U := by
      refine ⟨hr''.1, fun u hu => ?_, fun y => by simp [f']⟩
      rcases hU_src u hu with h | ⟨d, hd, rfl⟩
      · exact Or.inl h
      · exact cov _ hd
    have hpt' : BipPT side K.Adj f' := by
      refine ⟨?_, ?_, ?_⟩
      · intro y z hyz hf'
        obtain ⟨u, hu, huy⟩ := of_decide_eq_true hf'
        exact decide_eq_true ⟨u, hu, src_mono vm (hU_src u hu) y z hyz huy⟩
      · intro a
        rw [decide_eq_false_iff_not]
        rintro ⟨u, hu, hua⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
        have := (gspec t ht).2.1 _ hua
        rw [bip_term_off hb hptf ht a] at this
        exact Bool.false_ne_true this
      · intro a b hab
        simp only [f', decide_eq_true_eq]
        constructor
        · rintro ⟨u, hu, huab⟩
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
          exact bip_term_edge hb hptf ht hab ((gspec t ht).2.1 _ huab)
        · intro hadj
          obtain ⟨t, ht, htab⟩ := bip_bundle_term hb hptf hab hadj
          have hpi : Proj i (pr a.val b.val) = false := by
            simp only [Proj, pr, decide_eq_false_iff_not, not_or]
            exact ⟨by omega, by omega⟩
          exact ⟨g t, List.mem_map_of_mem ht, ((gspec t ht).2.2.1 _ hpi).trans htab⟩
    have hm := hmin f' M'' U hr'' hb'' hpt'
    have hUlen : U.length = T.length := List.length_map _
    omega
  exact ⟨{
    N := N, s0 := s0, k := k, side := side, K := K, hf := hf, hbip := hbip,
    h2N := h2N, hconn := hconn, M := M, hk1 := hk1, hMcard := hMcard,
    hMok := hMok, hMap := hMap, f := f, L := L, T := T, Q := Q,
    hr := hr, hb := hb, hptf := hptf, hmin := hmin, hQ := hQ,
    hs0_eq := by omega, hLT_eq := rfl, hL_eq := by omega, hQT_eq := by omega,
    hT_nodup := hT_nodup, hL_wc := hL_wc, hQ_wc := hQ_wc, hT_wc := hT_wc,
    hno_unused := hno_unused, hbest := hbest
  }, by dsimp only; omega⟩

namespace TightLone

def flip (tl : TightLone) : TightLone :=
  let side' : Fin tl.N → Bool := fun i => !tl.side i
  let M' : Finset (Fin tl.N × Fin tl.N) := tl.M.image Prod.swap
  have hbip' : ∀ u v, tl.K.Adj u v → side' u ≠ side' v := fun u v h => by
    have := tl.hbip u v h
    cases h1 : tl.side u <;> cases h2 : tl.side v <;> simp_all [side']
  have hptf_iff : ∀ f', BipPT side' tl.K.Adj f' ↔ BipPT tl.side tl.K.Adj f' := fun f' => by
    refine ⟨fun h => ⟨h.1, h.2.1, fun a b hab => h.2.2 a b ?_⟩,
      fun h => ⟨h.1, h.2.1, fun a b hab => h.2.2 a b ?_⟩⟩
    · cases h1 : tl.side a <;> cases h2 : tl.side b <;> simp_all [side']
    · cases h1 : tl.side a <;> cases h2 : tl.side b <;> simp_all [side']
  {
    N := tl.N, s0 := tl.s0, k := tl.k, side := side', K := tl.K,
    hf := tl.hf, hbip := hbip', h2N := tl.h2N, hconn := tl.hconn,
    M := M', hk1 := tl.hk1,
    hMcard := by
      rw [Finset.card_image_of_injective _ Prod.swap_injective, tl.hMcard]
    hMok := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hok := tl.hMok q hq
      exact ⟨by simp [side', hok.2.1], by simp [side', hok.1], hok.2.2.symm⟩
    hMap := by
      intro p hp q hq hne
      obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
      have hne0 : p0 ≠ q0 := fun h => hne (h ▸ rfl)
      have hap := tl.hMap p0 hp0 q0 hq0 hne0
      exact ⟨hap.2.2.2, hap.2.2.1, hap.2.1, hap.1⟩
    f := tl.f, L := tl.L, T := tl.T, Q := tl.Q,
    hr := tl.hr, hb := tl.hb, hptf := (hptf_iff tl.f).mpr tl.hptf,
    hmin := fun f' L' T' hr' hb' hpt' => tl.hmin f' L' T' hr' hb' ((hptf_iff f').mp hpt'),
    hQ := tl.hQ, hs0_eq := tl.hs0_eq, hLT_eq := tl.hLT_eq, hL_eq := tl.hL_eq,
    hQT_eq := tl.hQT_eq, hT_nodup := tl.hT_nodup, hL_wc := tl.hL_wc,
    hQ_wc := tl.hQ_wc, hT_wc := tl.hT_wc, hno_unused := tl.hno_unused, hbest := tl.hbest
  }

noncomputable def pick (tl : TightLone) (p : Fin tl.N × Fin tl.N) : (Fn ⊕ Fn) × Bool := by
  classical
  exact if h : tl.side p.1 = false ∧ tl.side p.2 = true ∧ tl.K.Adj p.1 p.2 then
    (bip_get_charge tl.hb (le_of_eq tl.hLT_eq) tl.hbest tl.hptf p h.1 h.2.1 h.2.2).choose
  else (.inl Zero, false)

theorem pick_spec (tl : TightLone) {p : Fin tl.N × Fin tl.N} (hp : p ∈ tl.M) :
    BipCharge tl.L tl.T p (tl.pick p) := by
  classical
  have hok := tl.hMok p hp
  simpa [pick, hok] using
    (bip_get_charge tl.hb (le_of_eq tl.hLT_eq) tl.hbest tl.hptf p hok.1 hok.2.1 hok.2.2).choose_spec

theorem pick_into (tl : TightLone) {p : Fin tl.N × Fin tl.N} (hp : p ∈ tl.M) :
    tl.pick p ∈ (tl.Q.disjSum tl.T.toFinset) ×ˢ (Finset.univ : Finset Bool) := by
  classical
  have c := tl.pick_spec hp
  simp only [Finset.mem_product, Finset.mem_univ, and_true]
  rcases hh : tl.pick p with ⟨u | t, b⟩
  · rw [hh] at c
    have hc : Credit tl.L u := by
      cases b
      · obtain ⟨_, _, _, fork⟩ := c; exact fork_credit fork
      · obtain ⟨_, _, _, fork⟩ := c; exact fork_credit fork
    exact Finset.mem_disjSum.mpr (Or.inl ⟨u, (tl.hQ u).mpr hc, rfl⟩)
  · rw [hh] at c
    have ht : t ∈ tl.T := by cases b <;> exact c.1
    exact Finset.mem_disjSum.mpr (Or.inr ⟨t, List.mem_toFinset.mpr ht, rfl⟩)

theorem pick_injOn (tl : TightLone) : Set.InjOn tl.pick tl.M := by
  classical
  intro a ha b hb' heq
  by_contra hne
  have hokA := tl.hMok a ha
  have hokB := tl.hMok b hb'
  have cb := tl.pick_spec hb'
  rw [← heq] at cb
  exact bip_different_charges tl.hf tl.hr tl.hb tl.hptf hokA.1 hokA.2.1 hokA.2.2
    hokB.1 hokB.2.1 hokB.2.2 (tl.hMap a ha b hb' hne) _ (tl.pick_spec ha) cb

theorem pick_surj (tl : TightLone) :
    ∀ slot ∈ (tl.Q.disjSum tl.T.toFinset) ×ˢ (Finset.univ : Finset Bool),
      ∃ p ∈ tl.M, tl.pick p = slot := by
  classical
  let S := (tl.Q.disjSum tl.T.toFinset) ×ˢ (Finset.univ : Finset Bool)
  have hsub : tl.M.image tl.pick ⊆ S := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact tl.pick_into hp
  have hcard : (tl.M.image tl.pick).card = S.card := by
    rw [Finset.card_image_of_injOn tl.pick_injOn, tl.hMcard]
    simp only [S, Finset.card_product, Finset.card_disjSum, Finset.card_univ, Fintype.card_bool]
    rw [List.toFinset_card_of_nodup tl.hT_nodup]
    have := tl.hQT_eq; omega
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  intro slot hslot
  have hslot' : slot ∈ tl.M.image tl.pick := heq.symm ▸ hslot
  exact Finset.mem_image.mp hslot'

theorem pick_eq_of_charge (tl : TightLone) {p q : Fin tl.N × Fin tl.N}
    (hp : p ∈ tl.M) (hq : q ∈ tl.M) {slot : (Fn ⊕ Fn) × Bool}
    (hcp : BipCharge tl.L tl.T p slot) (hcq : BipCharge tl.L tl.T q slot) : p = q := by
  by_contra hne
  have hokA := tl.hMok p hp
  have hokB := tl.hMok q hq
  exact bip_different_charges tl.hf tl.hr tl.hb tl.hptf hokA.1 hokA.2.1 hokA.2.2
    hokB.1 hokB.2.1 hokB.2.2 (tl.hMap p hp q hq hne) slot hcp hcq

noncomputable def eA (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) : Fin tl.N × Fin tl.N :=
  (tl.pick_surj (.inl u, false) (by classical simp [hu])).choose

theorem eA_mem (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) : tl.eA hu ∈ tl.M :=
  (tl.pick_surj (.inl u, false) (by classical simp [hu])).choose_spec.1

theorem eA_pick (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) : tl.pick (tl.eA hu) = (.inl u, false) :=
  (tl.pick_surj (.inl u, false) (by classical simp [hu])).choose_spec.2

theorem eA_charge (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) :
    BipCharge tl.L tl.T (tl.eA hu) (.inl u, false) :=
  tl.eA_pick hu ▸ tl.pick_spec (tl.eA_mem hu)

noncomputable def eB (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) : Fin tl.N × Fin tl.N :=
  (tl.pick_surj (.inl u, true) (by classical simp [hu])).choose

theorem eB_mem (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) : tl.eB hu ∈ tl.M :=
  (tl.pick_surj (.inl u, true) (by classical simp [hu])).choose_spec.1

theorem eB_pick (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) : tl.pick (tl.eB hu) = (.inl u, true) :=
  (tl.pick_surj (.inl u, true) (by classical simp [hu])).choose_spec.2

theorem eB_charge (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) :
    BipCharge tl.L tl.T (tl.eB hu) (.inl u, true) :=
  tl.eB_pick hu ▸ tl.pick_spec (tl.eB_mem hu)

noncomputable def eT1 (tl : TightLone) {t : Fn} (ht : t ∈ tl.T) : Fin tl.N × Fin tl.N :=
  (tl.pick_surj (.inr t, false) (by classical simp [ht])).choose

theorem eT1_mem (tl : TightLone) {t : Fn} (ht : t ∈ tl.T) : tl.eT1 ht ∈ tl.M :=
  (tl.pick_surj (.inr t, false) (by classical simp [ht])).choose_spec.1

theorem eT1_pick (tl : TightLone) {t : Fn} (ht : t ∈ tl.T) : tl.pick (tl.eT1 ht) = (.inr t, false) :=
  (tl.pick_surj (.inr t, false) (by classical simp [ht])).choose_spec.2

theorem eT1_charge (tl : TightLone) {t : Fn} (ht : t ∈ tl.T) :
    BipCharge tl.L tl.T (tl.eT1 ht) (.inr t, false) :=
  tl.eT1_pick ht ▸ tl.pick_spec (tl.eT1_mem ht)

noncomputable def eT2 (tl : TightLone) {t : Fn} (ht : t ∈ tl.T) : Fin tl.N × Fin tl.N :=
  (tl.pick_surj (.inr t, true) (by classical simp [ht])).choose

theorem eT2_mem (tl : TightLone) {t : Fn} (ht : t ∈ tl.T) : tl.eT2 ht ∈ tl.M :=
  (tl.pick_surj (.inr t, true) (by classical simp [ht])).choose_spec.1

theorem eT2_pick (tl : TightLone) {t : Fn} (ht : t ∈ tl.T) : tl.pick (tl.eT2 ht) = (.inr t, true) :=
  (tl.pick_surj (.inr t, true) (by classical simp [ht])).choose_spec.2

theorem eT2_charge (tl : TightLone) {t : Fn} (ht : t ∈ tl.T) :
    BipCharge tl.L tl.T (tl.eT2 ht) (.inr t, true) :=
  tl.eT2_pick ht ▸ tl.pick_spec (tl.eT2_mem ht)

def HasA (tl : TightLone) (w : Fn) : Prop := ∃ a : Fin tl.N, tl.side a = false ∧ w (pt a.val) = true
def HasB (tl : TightLone) (w : Fn) : Prop := ∃ b : Fin tl.N, tl.side b = true ∧ w (pt b.val) = true
def PureA (tl : TightLone) (w : Fn) : Prop := tl.HasA w ∧ ¬ tl.HasB w
def PureB (tl : TightLone) (w : Fn) : Prop := tl.HasB w ∧ ¬ tl.HasA w
def Both (tl : TightLone) (w : Fn) : Prop := tl.HasA w ∧ tl.HasB w

theorem q_both (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) : tl.Both u := by
  obtain ⟨_, _, _, fA⟩ := tl.eA_charge hu
  obtain ⟨_, _, _, fB⟩ := tl.eB_charge hu
  have hokA := tl.hMok _ (tl.eA_mem hu)
  have hokB := tl.hMok _ (tl.eB_mem hu)
  exact ⟨⟨(tl.eA hu).1, hokA.1, fork_hot fA⟩, ⟨(tl.eB hu).2, hokB.2.1, fork_hot fB⟩⟩

theorem term_gate (tl : TightLone) {t : Fn} (ht : t ∈ tl.T) :
    ∃ w ∈ tl.L, w.1 = t ∧ w.2.2.2 = true ∧
      w.2.1 (pt (tl.eT1 ht).1.val) = true ∧ w.2.2.1 (pt (tl.eT1 ht).2.val) = true ∧
      w.2.1 (pt (tl.eT2 ht).2.val) = true ∧ w.2.2.1 (pt (tl.eT2 ht).1.val) = true := by
  obtain ⟨_, w1, hw1, ew1, op1, ha1, hb1⟩ := tl.eT1_charge ht
  obtain ⟨_, w2, hw2, ew2, _, hb2, ha2⟩ := tl.eT2_charge ht
  obtain rfl := output_unique tl.hr hw1 hw2 (ew1.trans ew2.symm)
  exact ⟨w1, hw1, ew1, op1, ha1, hb1, hb2, ha2⟩

theorem term_operands_both (tl : TightLone) {t : Fn} (ht : t ∈ tl.T)
    {w : Ent} (hw : w ∈ tl.L) (ew : w.1 = t) :
    tl.Both w.2.1 ∧ tl.Both w.2.2.1 := by
  obtain ⟨w0, hw0, ew0, _, ha1, hb1, hb2, ha2⟩ := tl.term_gate ht
  obtain rfl := output_unique tl.hr hw hw0 (ew.trans ew0.symm)
  have h1 := tl.hMok _ (tl.eT1_mem ht)
  have h2 := tl.hMok _ (tl.eT2_mem ht)
  exact ⟨⟨⟨_, h1.1, ha1⟩, ⟨_, h2.2.1, hb2⟩⟩, ⟨⟨_, h2.1, ha2⟩, ⟨_, h1.2.1, hb1⟩⟩⟩

theorem T_nonempty (tl : TightLone) : tl.T ≠ [] := by
  have h2N := tl.h2N
  have hreach := tl.hconn ⟨0, by omega⟩ ⟨1, by omega⟩
  cases hreach using Relation.ReflTransGen.head_induction_on with
  | head hab _ _ =>
    obtain ⟨t, ht, _⟩ := bip_bundle_term tl.hb tl.hptf (tl.hbip _ _ hab) hab
    intro heq; simp [heq] at ht

noncomputable def A_edges (tl : TightLone) : Finset (Fn × Fn) := by
  classical exact (wires tl.L).toFinset

theorem A_edges_mem (tl : TightLone) {u v : Fn} : (u, v) ∈ tl.A_edges ↔ Link tl.L u v := by
  classical simp [A_edges, wire_mem]

theorem wires_nodup_of_red {L : List Ent} (hr : Red L) : (wires L).Nodup := by
  induction L with
  | nil => simp [wires]
  | cons e L ih =>
    simp only [wires, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
    have hne : e.2.1 ≠ e.2.2.1 := red_operands_ne hr e List.mem_cons_self
    have hnotmem (u : Fn) : (u, e.1) ∉ wires L := by
      intro hm
      obtain ⟨d, hd, _, heq⟩ := wire_mem.mp hm
      exact red_new hr (Or.inr ⟨d, hd, heq⟩)
    refine ⟨?_, ?_, ih (red_tail hr)⟩
    · simp only [List.mem_cons, Prod.mk.injEq, not_or]
      exact ⟨fun h => hne h.1, hnotmem e.2.1⟩
    · exact hnotmem e.2.2.1

theorem A_edges_card (tl : TightLone) : tl.A_edges.card = 2 * tl.L.length := by
  classical
  change (wires tl.L).toFinset.card = 2 * tl.L.length
  rw [List.toFinset_card_of_nodup (wires_nodup_of_red tl.hr), wires_length]

noncomputable def V_verts (tl : TightLone) : Finset Fn := by
  classical
  exact (Finset.univ : Finset (Fin tl.N)).image (fun i => Proj i.val) ∪
    (tl.L.map Prod.fst).toFinset

theorem V_verts_wc (tl : TightLone) {x : Fn} (hx : x ∈ tl.V_verts) : WireComp tl.L x (Proj 0) := by
  classical
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have hreach := tl.hconn i ⟨0, by have := tl.h2N; omega⟩
    have hadj : ∀ a b : Fin tl.N, tl.K.Adj a b → WireComp tl.L (Proj a.val) (Proj b.val) := by
      intro a b hab
      obtain ⟨t, ht, on⟩ := bip_bundle_term tl.hb tl.hptf (tl.hbip a b hab) hab
      have hconn' (x y : Fin tl.N) (hon : t (pr x.val y.val) = true) : WireComp tl.L (Proj x.val) t := by
        have diff : t (pt y.val) ≠ t (pr x.val y.val) := by
          rw [bip_term_off tl.hb tl.hptf ht y, hon]; decide
        exact wireComp_of_reaches (reaches_input tl.hb.1 (tl.hb.2.1 t ht) (pair_away x.val y.val) diff)
      exact Relation.EqvGen.trans _ _ _ (hconn' a b on)
        (Relation.EqvGen.symm _ _ (hconn' b a (pair_comm _ _ ▸ on)))
    have hgo : ∀ a b : Fin tl.N, GReach tl.K a b → WireComp tl.L (Proj a.val) (Proj b.val) := by
      intro a b h
      induction h with
      | refl => exact Relation.EqvGen.refl _
      | tail _ step ih => exact Relation.EqvGen.trans _ _ _ ih (hadj _ _ step)
    exact hgo i ⟨0, by have := tl.h2N; omega⟩ hreach
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact tl.hL_wc e he

theorem A_edges_endpoints (tl : TightLone) {p : Fn × Fn} (hp : p ∈ tl.A_edges) :
    p.1 ∈ tl.V_verts ∧ p.2 ∈ tl.V_verts := by
  classical
  obtain ⟨e, he, rd, heq⟩ := tl.A_edges_mem.mp hp
  constructor
  · rcases source_operand tl.hr.1 he rd with (⟨c, hc⟩ | ⟨i, hi⟩) | ⟨d, hd, hdeq⟩
    · rcases rd with h | h
      · exact ((red_no_const tl.hr e he c).1 (h.trans hc)).elim
      · exact ((red_no_const tl.hr e he c).2 (h.trans hc)).elim
    · have hiN : i < tl.N := tl.hno_unused e he i (by change Reads e (fun y => y i); rw [← hi]; exact rd)
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨i, hiN⟩, Finset.mem_univ _, hi.symm⟩)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, hdeq⟩))
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, heq⟩))

theorem restore_lower_bound (tl : TightLone) (E : Finset (Fn × Fn))
    (hrest : ∀ col : Fn → Fn, (∀ p ∈ E, col p.1 = col p.2) →
      ∀ u v, Link tl.L u v → col u = col v) :
    tl.N - 1 + tl.L.length ≤ E.card := by
  classical
  let v0 : Fin tl.N := ⟨0, by have := tl.h2N; omega⟩
  let xs := ((Finset.univ : Finset (Fin tl.N)).erase v0).toList
  have hnd : xs.Nodup := Finset.nodup_toList _
  have hv0_not : v0 ∉ xs := by simp [xs]
  let F := xs.map fun v => (v, v0)
  have hF : FreshPairs F := star_fresh v0 xs hnd hv0_not
  let var (a : Fin tl.N) := Proj a.val
  let B := F.map fun p => (var p.1, var p.2)
  let A := tl.L.map (fun e => (e.1, e.2.1)) ++ B
  have hB : FreshPairs B := fresh_map var (fun _ _ h => Fin.ext (proj_inj h)) F hF
  have hA : FreshPairs A := gate_fresh B hB (by
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩⟩) tl.L tl.hr
  have bd := compare_edges A E hA (by
    intro col same p hp
    have wire := hrest col same
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact (wire _ _ ⟨e, he, Or.inl rfl, rfl⟩).symm
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
      have hwc : WireComp tl.L (var v) (var v0) :=
        tl.V_verts_wc (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩))
      exact wireComp_color col wire hwc)
  have hBlen : B.length = tl.N - 1 := by
    simp only [B, F, xs, List.length_map, Finset.length_toList,
      Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
  simp only [A, List.length_append, List.length_map, hBlen] at bd
  omega

def ReconvPair (tl : TightLone) (u : Fn) (d1 d2 : Ent) : Prop :=
  d1 ∈ tl.L ∧ d2 ∈ tl.L ∧ d1 ≠ d2 ∧ Reads d1 u ∧ Reads d2 u ∧
    ∃ z, Reaches tl.L d1.1 z ∧ Reaches tl.L d2.1 z

theorem reconv_pair_symm (tl : TightLone) {u : Fn} {d1 d2 : Ent}
    (h : tl.ReconvPair u d1 d2) : tl.ReconvPair u d2 d1 :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2.1, h.2.2.2.1,
    let ⟨z, h1, h2⟩ := h.2.2.2.2.2; ⟨z, h2, h1⟩⟩

theorem reconv_unique_pair (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) :
    ∃ d1 d2, tl.ReconvPair u d1 d2 ∧
      ∀ e1 e2, tl.ReconvPair u e1 e2 → (e1 = d1 ∧ e2 = d2) ∨ (e1 = d2 ∧ e2 = d1) := by
  classical
  obtain ⟨d1, hd1, d2, hd2, hne12, rd1, rd2, z0, pz1, pz2⟩ := (tl.hQ u).mp hu
  have hp12 : tl.ReconvPair u d1 d2 := ⟨hd1, hd2, hne12, rd1, rd2, z0, pz1, pz2⟩
  refine ⟨d1, d2, hp12, ?_⟩
  intro e1 e2 hpe
  by_contra hnot
  have hex : ∃ x1 x2 y1 y2 : Ent,
      x1 ≠ x2 ∧ y1 ≠ x1 ∧ y1 ≠ x2 ∧ y2 ≠ x1 ∧ y2 ≠ x2 ∧
      tl.ReconvPair u x1 y1 ∧ tl.ReconvPair u x2 y2 := by
    by_cases h11 : e1 = d1
    · have he2d2 : e2 ≠ d2 := fun h => hnot (Or.inl ⟨h11, h⟩)
      exact ⟨d2, e2, d1, d1, he2d2.symm, hne12, h11 ▸ hpe.2.2.1, hne12, h11 ▸ hpe.2.2.1,
        tl.reconv_pair_symm hp12, h11 ▸ tl.reconv_pair_symm hpe⟩
    · by_cases h12 : e1 = d2
      · have he2d1 : e2 ≠ d1 := fun h => hnot (Or.inr ⟨h12, h⟩)
        exact ⟨d1, e2, d2, d2, he2d1.symm, hne12.symm, h12 ▸ hpe.2.2.1, hne12.symm, h12 ▸ hpe.2.2.1,
          hp12, h12 ▸ tl.reconv_pair_symm hpe⟩
      · by_cases h21 : e2 = d1
        · exact ⟨d2, e1, d1, d1, fun h => h12 h.symm, hne12, h21 ▸ hpe.2.2.1.symm, hne12, h21 ▸ hpe.2.2.1.symm,
            tl.reconv_pair_symm hp12, h21 ▸ hpe⟩
        · by_cases h22 : e2 = d2
          · exact ⟨d1, e1, d2, d2, fun h => h11 h.symm, hne12.symm, h22 ▸ hpe.2.2.1.symm, hne12.symm, h22 ▸ hpe.2.2.1.symm,
              hp12, h22 ▸ hpe⟩
          · exact ⟨d1, e1, d2, e2, fun h => h11 h.symm, hne12.symm, fun h => h12 h.symm,
              fun h => h21 h, hpe.2.2.1.symm, hp12, hpe⟩
  obtain ⟨x1, x2, y1, y2, hx12, hy1x1, hy1x2, hy2x1, hy2x2, hpx1, hpx2⟩ := hex
  let choose (w : Fn) : Fn := if h : Credit tl.L w then h.choose.1 else w
  have cspec (w : Fn) (hw : w ∈ tl.Q) : Link tl.L w (choose w) ∧
      ∃ v, v ≠ choose w ∧ Link tl.L w v ∧ ∃ z, Reaches tl.L (choose w) z ∧ Reaches tl.L v z := by
    have h := (tl.hQ w).mp hw
    obtain ⟨hd, e, he, ne, rd, re, z, pd, pe⟩ := h.choose_spec
    simp only [choose, dite_eq_left h]
    exact ⟨⟨_, hd, rd, rfl⟩, e.1, fun eq => ne (output_unique tl.hr he hd eq).symm,
      ⟨e, he, re, rfl⟩, z, pd, pe⟩
  let D0 : Finset (Fn × Fn) := (tl.Q.erase u).image (fun w => (w, choose w))
  let D : Finset (Fn × Fn) := insert (u, x1.1) (insert (u, x2.1) D0)
  have hx1_ne_x2 : x1.1 ≠ x2.1 := fun eq => hx12 (output_unique tl.hr hpx1.1 hpx2.1 eq)
  have hnot1 : (u, x1.1) ∉ insert (u, x2.1) D0 := by
    simp only [Finset.mem_insert, Prod.mk.injEq, Finset.mem_image, Finset.mem_erase, D0]
    rintro (⟨_, heq⟩ | ⟨w, ⟨hwu, _⟩, heq1, _⟩)
    · exact hx1_ne_x2 heq
    · exact hwu heq1
  have hnot2 : (u, x2.1) ∉ D0 := by
    simp only [Finset.mem_image, Finset.mem_erase, Prod.mk.injEq, D0]
    rintro ⟨w, ⟨hwu, _⟩, heq1, _⟩
    exact hwu heq1
  have hDcard : D.card = tl.Q.card + 1 := by
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      Finset.card_erase_of_mem hu]
    have hpos := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  have hDsub : D ⊆ tl.A_edges := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact tl.A_edges_mem.mpr ⟨x1, hpx1.1, hpx1.2.2.2.1, rfl⟩
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · exact tl.A_edges_mem.mpr ⟨x2, hpx2.1, hpx2.2.2.2.1, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
        exact tl.A_edges_mem.mpr (cspec w (Finset.mem_erase.mp hw).2).1
  let E := tl.A_edges \ D
  have hEcard : E.card + (tl.Q.card + 1) = 2 * tl.L.length := by
    have h1 := Finset.card_sdiff_add_card_eq_card hDsub
    rw [tl.A_edges_card, hDcard] at h1
    exact h1
  have hrest : ∀ col : Fn → Fn, (∀ p ∈ E, col p.1 = col p.2) →
      ∀ a b, Link tl.L a b → col a = col b := by
    intro col same
    have go (m : ℕ) (a b : Fn) (hm : m = tl.L.length - rank tl.L a) (edge : Link tl.L a b) :
        col a = col b := by
      induction m using Nat.strong_induction_on generalizing a b with
      | ind m ih =>
        have base {v : Fn} (hv : Link tl.L a v) (hkeep : (a, v) ∉ D) : col a = col v :=
          same _ (Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr hv, hkeep⟩)
        have later (v z : Fn) (ev : Link tl.L a v) (pz : Reaches tl.L v z) : col v = col z := by
          apply reach_color col pz
          intro p q path pq
          have lt := (link_rank tl.hr ev).trans_le (reach_rank tl.hr path)
          have lb := rank_bound tl.L p
          exact ih _ (by omega) p q rfl pq
        by_cases hd : (a, b) ∈ D
        swap
        · exact base edge hd
        rcases Finset.mem_insert.mp hd with heq | hd
        · obtain ⟨ha, hb⟩ := Prod.mk.inj heq
          subst ha; subst hb
          obtain ⟨z, px1z, py1z⟩ := hpx1.2.2.2.2.2
          have ey1 : Link tl.L a y1.1 := ⟨y1, hpx1.2.1, hpx1.2.2.2.2.1, rfl⟩
          have hkeep : (a, y1.1) ∉ D := by
            simp only [D, Finset.mem_insert, Prod.mk.injEq, Finset.mem_image, Finset.mem_erase, D0]
            rintro (⟨_, heq⟩ | ⟨_, heq⟩ | ⟨w, ⟨hwu, _⟩, heq1, _⟩)
            · exact hy1x1 (output_unique tl.hr hpx1.2.1 hpx1.1 heq)
            · exact hy1x2 (output_unique tl.hr hpx1.2.1 hpx2.1 heq)
            · exact hwu heq1
          exact (base ey1 hkeep).trans ((later y1.1 z ey1 py1z).trans (later x1.1 z edge px1z).symm)
        · rcases Finset.mem_insert.mp hd with heq | hd
          · obtain ⟨ha, hb⟩ := Prod.mk.inj heq
            subst ha; subst hb
            obtain ⟨z, px2z, py2z⟩ := hpx2.2.2.2.2.2
            have ey2 : Link tl.L a y2.1 := ⟨y2, hpx2.2.1, hpx2.2.2.2.2.1, rfl⟩
            have hkeep : (a, y2.1) ∉ D := by
              simp only [D, Finset.mem_insert, Prod.mk.injEq, Finset.mem_image, Finset.mem_erase, D0]
              rintro (⟨_, heq⟩ | ⟨_, heq⟩ | ⟨w, ⟨hwu, _⟩, heq1, _⟩)
              · exact hy2x1 (output_unique tl.hr hpx2.2.1 hpx1.1 heq)
              · exact hy2x2 (output_unique tl.hr hpx2.2.1 hpx2.1 heq)
              · exact hwu heq1
            exact (base ey2 hkeep).trans ((later y2.1 z ey2 py2z).trans (later x2.1 z edge px2z).symm)
          · obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hd
            obtain ⟨ha, hb⟩ := Prod.mk.inj heq
            subst ha; subst hb
            obtain ⟨hwu, hwQ⟩ := Finset.mem_erase.mp hw
            obtain ⟨_, v, hne, ev, z, pv, pw⟩ := cspec w hwQ
            have hkeep : (w, v) ∉ D := by
              simp only [D, Finset.mem_insert, Prod.mk.injEq, Finset.mem_image, Finset.mem_erase, D0]
              rintro (⟨heq, _⟩ | ⟨heq, _⟩ | ⟨w', _, heq1, heq2⟩)
              · exact hwu heq
              · exact hwu heq
              · subst heq1; exact hne heq2.symm
            exact (base ev hkeep).trans ((later v z ev pw).trans (later _ z edge pv).symm)
    exact fun a b e => go _ a b rfl e
  have hbd := tl.restore_lower_bound E hrest
  have hLeq := tl.hL_eq
  omega

noncomputable def c1 (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) : Ent :=
  (tl.reconv_unique_pair hu).choose

noncomputable def c2 (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) : Ent :=
  (tl.reconv_unique_pair hu).choose_spec.choose

theorem c1_c2_reconv (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) :
    tl.ReconvPair u (tl.c1 hu) (tl.c2 hu) :=
  (tl.reconv_unique_pair hu).choose_spec.choose_spec.1

theorem c1_c2_unique (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) {e1 e2 : Ent}
    (h : tl.ReconvPair u e1 e2) :
    (e1 = tl.c1 hu ∧ e2 = tl.c2 hu) ∨ (e1 = tl.c2 hu ∧ e2 = tl.c1 hu) :=
  (tl.reconv_unique_pair hu).choose_spec.choose_spec.2 e1 e2 h

noncomputable def D_drop (tl : TightLone) : Finset (Fn × Fn) := by
  classical
  exact tl.Q.attach.image fun x => (x.1, (tl.c1 x.2).1)

noncomputable def E_wires (tl : TightLone) : Finset (Fn × Fn) :=
  tl.A_edges \ tl.D_drop

theorem D_drop_mem (tl : TightLone) {p : Fn × Fn} :
    p ∈ tl.D_drop ↔ ∃ (u : Fn) (hu : u ∈ tl.Q), p = (u, (tl.c1 hu).1) := by
  classical
  simp only [D_drop, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨u, hu, heq⟩ => ⟨u, hu, heq.symm⟩, fun ⟨u, hu, heq⟩ => ⟨u, hu, heq.symm⟩⟩

theorem D_drop_sub (tl : TightLone) : tl.D_drop ⊆ tl.A_edges := by
  intro p hp
  obtain ⟨u, hu, rfl⟩ := tl.D_drop_mem.mp hp
  have h := tl.c1_c2_reconv hu
  exact tl.A_edges_mem.mpr ⟨tl.c1 hu, h.1, h.2.2.2.1, rfl⟩

theorem D_drop_card (tl : TightLone) : tl.D_drop.card = tl.Q.card := by
  classical
  change (tl.Q.attach.image fun x => (x.1, (tl.c1 x.2).1)).card = tl.Q.card
  rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Prod.fst h)),
    Finset.card_attach]

theorem E_wires_card (tl : TightLone) : tl.E_wires.card = tl.N - 1 + tl.L.length := by
  have h := Finset.card_sdiff_add_card_eq_card tl.D_drop_sub
  rw [tl.A_edges_card, tl.D_drop_card] at h
  have hL := tl.hL_eq
  change (tl.A_edges \ tl.D_drop).card = _
  omega

theorem E_wires_restores (tl : TightLone) (col : Fn → Fn)
    (same : ∀ p ∈ tl.E_wires, col p.1 = col p.2) :
    ∀ u v, Link tl.L u v → col u = col v := by
  have go (m : ℕ) (u v : Fn) (hm : m = tl.L.length - rank tl.L u) (edge : Link tl.L u v) :
      col u = col v := by
    induction m using Nat.strong_induction_on generalizing u v with
    | ind m ih =>
      have base {x : Fn} (hx : Link tl.L u x) (hkeep : (u, x) ∉ tl.D_drop) : col u = col x :=
        same _ (Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr hx, hkeep⟩)
      by_cases hd : (u, v) ∈ tl.D_drop
      swap
      · exact base edge hd
      obtain ⟨w, hw, heq⟩ := tl.D_drop_mem.mp hd
      obtain ⟨hu', hv'⟩ := Prod.mk.inj heq
      subst hu'; subst hv'
      have hrec := tl.c1_c2_reconv hw
      obtain ⟨z, p1, p2⟩ := hrec.2.2.2.2.2
      have ec2 : Link tl.L u (tl.c2 hw).1 := ⟨tl.c2 hw, hrec.2.1, hrec.2.2.2.2.1, rfl⟩
      have hkeep : (u, (tl.c2 hw).1) ∉ tl.D_drop := by
        intro hm'
        obtain ⟨w', hw', heq'⟩ := tl.D_drop_mem.mp hm'
        obtain ⟨hwu', eq2⟩ := Prod.mk.inj heq'
        subst hwu'
        exact hrec.2.2.1 (output_unique tl.hr hrec.1 hrec.2.1 eq2.symm)
      have later (x : Fn) (ex : Link tl.L u x) (px : Reaches tl.L x z) : col x = col z := by
        apply reach_color col px
        intro a b path ab
        have lt := (link_rank tl.hr ex).trans_le (reach_rank tl.hr path)
        have lb := rank_bound tl.L a
        exact ih _ (by omega) a b rfl ab
      exact (base ec2 hkeep).trans ((later _ ec2 p2).trans (later _ edge p1).symm)
  exact fun u v e => go _ u v rfl e

def EAdj (E : Finset (Fn × Fn)) (x y : Fn) : Prop := (x, y) ∈ E ∨ (y, x) ∈ E
abbrev EReach (E : Finset (Fn × Fn)) := Relation.ReflTransGen (EAdj E)

theorem EReach_symm {E : Finset (Fn × Fn)} {x y : Fn} (h : EReach E x y) : EReach E y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih =>
    exact (Relation.ReflTransGen.single (show EAdj E _ _ from step.elim Or.inr Or.inl)).trans ih

theorem EReach_color {α : Type} {E : Finset (Fn × Fn)} (col : Fn → α)
    (same : ∀ p ∈ E, col p.1 = col p.2) {x y : Fn} (h : EReach E x y) : col x = col y := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    rcases step with h1 | h2
    · exact ih.trans (same _ h1)
    · exact ih.trans (same _ h2).symm

theorem EReach_mono {E1 E2 : Finset (Fn × Fn)} (hsub : E1 ⊆ E2) {x y : Fn}
    (h : EReach E1 x y) : EReach E2 x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact ih.tail (step.elim (fun s => Or.inl (hsub s)) (fun s => Or.inr (hsub s)))

theorem E_wires_bridge (tl : TightLone) {e0 : Fn × Fn} (he0 : e0 ∈ tl.E_wires) :
    ¬ EReach (tl.E_wires.erase e0) e0.1 e0.2 := by
  classical
  intro hreach
  have hrest : ∀ col : Fn → Fn, (∀ p ∈ tl.E_wires.erase e0, col p.1 = col p.2) →
      ∀ u v, Link tl.L u v → col u = col v := by
    intro col same
    apply tl.E_wires_restores col
    intro p hp
    by_cases hpe : p = e0
    · subst hpe; exact EReach_color col same hreach
    · exact same p (Finset.mem_erase.mpr ⟨hpe, hp⟩)
  have hbd := tl.restore_lower_bound (tl.E_wires.erase e0) hrest
  have hcard : (tl.E_wires.erase e0).card + 1 = tl.E_wires.card := Finset.card_erase_add_one he0
  have hew := tl.E_wires_card
  omega

theorem V_verts_src (tl : TightLone) {w : Fn} (hw : w ∈ tl.V_verts) : Src tl.L w := by
  classical
  rcases Finset.mem_union.mp hw with h | h
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact Or.inl (Or.inr ⟨i.val, rfl⟩)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact Or.inr ⟨e, he, rfl⟩

theorem V_verts_ne_const (tl : TightLone) {w : Fn} (hw : w ∈ tl.V_verts) (c : Bool) :
    w ≠ fun _ => c := by
  classical
  rcases Finset.mem_union.mp hw with h | h
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact proj_ne_const i.val c
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact fun eq => tl.hr.2.1 e he (Or.inl ⟨c, eq⟩)

theorem V_verts_zero_false (tl : TightLone) {w : Fn} (hw : w ∈ tl.V_verts) :
    w (fun _ => false) = false := by
  cases h : w (fun _ => false)
  · rfl
  · exfalso
    apply tl.V_verts_ne_const hw true
    funext y
    exact src_mono tl.hr.1 (tl.V_verts_src hw) _ y (by simp) h

theorem src_zero_false_of_ne_one {L : List Ent} (hv : Valid L) {w : Fn} (sw : Src L w)
    (hne : w ≠ fun _ => true) : w (fun _ => false) = false := by
  cases h : w (fun _ => false)
  · rfl
  · exfalso
    apply hne
    funext y
    exact src_mono hv sw _ y (by simp) h

theorem reaches_of_hot_in_cone {L : List Ent} (hv : Valid L) {t w : Fn}
    (sw : Src (cone L t) w) (hne : w ≠ fun _ => true) {a : ℕ} (hot : w (pt a) = true) :
    Reaches (cone L t) (Proj a) w := by
  have hz : w (fun _ => false) = false := src_zero_false_of_ne_one (cone_valid hv t) sw hne
  have diff : w (fun _ => false) ≠ w (pt a) := by rw [hz, hot]; decide
  have away : Away a (fun _ => false) (pt a) := fun i hi => by simp [pt, hi]
  exact reaches_input (cone_valid hv t) sw away diff

theorem reaches_mono {L1 L2 : List Ent} (hsub : ∀ e ∈ L1, e ∈ L2) {u v : Fn}
    (h : Reaches L1 u v) : Reaches L2 u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih =>
    obtain ⟨e, he, rd, rfl⟩ := step
    exact ih.tail ⟨e, hsub e he, rd, rfl⟩

theorem reaches_in_cone {L : List Ent} {u v t : Fn}
    (huv : Reaches L u v) (hvt : Reaches L v t) : Reaches (cone L t) u v := by
  induction huv with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y hux step ih =>
    obtain ⟨e, he, rd, rfl⟩ := step
    have hxt : Reaches L x t := (Relation.ReflTransGen.single ⟨e, he, rd, rfl⟩).trans hvt
    exact (ih hxt).tail ⟨e, cone_mem.mpr ⟨he, hvt⟩, rd, rfl⟩

theorem cone_readers_of_Q (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) {t : Fn} {a : ℕ}
    (hfork : Fork (cone tl.L t) a u) :
    tl.c1 hu ∈ cone tl.L t ∧ tl.c2 hu ∈ cone tl.L t ∧
      ∀ d ∈ cone tl.L t, Reads d u → d = tl.c1 hu ∨ d = tl.c2 hu := by
  obtain ⟨_, _, _, _, d1, hd1, d2, hd2, hne, rd1, rd2⟩ := hfork
  obtain ⟨hd1L, hd1t⟩ := cone_mem.mp hd1
  obtain ⟨hd2L, hd2t⟩ := cone_mem.mp hd2
  have hp : tl.ReconvPair u d1 d2 := ⟨hd1L, hd2L, hne, rd1, rd2, t, hd1t, hd2t⟩
  have hmem : tl.c1 hu ∈ cone tl.L t ∧ tl.c2 hu ∈ cone tl.L t := by
    rcases tl.c1_c2_unique hu hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hd1, hd2⟩
    · exact ⟨hd2, hd1⟩
  refine ⟨hmem.1, hmem.2, ?_⟩
  intro d hd rdd
  by_cases h1 : d = tl.c1 hu
  · exact Or.inl h1
  by_cases h2 : d = tl.c2 hu
  · exact Or.inr h2
  exfalso
  obtain ⟨hdL, hdt⟩ := cone_mem.mp hd
  have hrec := tl.c1_c2_reconv hu
  have hp' : tl.ReconvPair u (tl.c1 hu) d :=
    ⟨hrec.1, hdL, fun eq => h1 eq.symm, hrec.2.2.2.1, rdd, t, (cone_mem.mp hmem.1).2, hdt⟩
  rcases tl.c1_c2_unique hu hp' with ⟨_, heq⟩ | ⟨heq, _⟩
  · exact h2 heq
  · exact hrec.2.2.1 heq

theorem eA_stop (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) {t : Fn} (ht : t ∈ tl.T)
    (hon : t (pr (tl.eA hu).1.val (tl.eA hu).2.val) = true) :
    ∃ h, Stop (cone tl.L t) (tl.eA hu).2.val (tl.eA hu).1.val h ∧ h.1 ≠ t := by
  have hv := cone_valid tl.hb.1 t
  have st := term_source (tl.hb.2.1 t ht)
  have offA := bip_term_off tl.hb tl.hptf ht (tl.eA hu).1
  have offB := bip_term_off tl.hb tl.hptf ht (tl.eA hu).2
  rcases cone_walk hv st offB offA (pair_comm _ _ ▸ hon) with ⟨w, fw⟩ | ⟨h, sh⟩
  · exfalso
    have hwQ : w ∈ tl.Q := (tl.hQ w).mpr (fork_credit fw)
    have hch : BipCharge tl.L tl.T (tl.eA hu) (.inl w, true) := ⟨t, ht, hon, fw⟩
    have heq := tl.pick_eq_of_charge (tl.eA_mem hu) (tl.eB_mem hwQ) hch (tl.eB_charge hwQ)
    have hp := congrArg tl.pick heq
    rw [tl.eA_pick hu, tl.eB_pick hwQ] at hp
    simp at hp
  · refine ⟨h, sh, ?_⟩
    intro hht
    obtain ⟨_, _, _, _, hhK, op, _, _, x, y, rx, ry, hx, hy, hxy⟩ := sh
    have hhL := (cone_mem.mp hhK).1
    rcases rx with h1 | h1 <;> rcases ry with h2 | h2
    · exact hxy (h1.symm.trans h2)
    · have hch : BipCharge tl.L tl.T (tl.eA hu) (.inr t, true) :=
        ⟨ht, h, hhL, hht, op, h1 ▸ hx, h2 ▸ hy⟩
      have heq := tl.pick_eq_of_charge (tl.eA_mem hu) (tl.eT2_mem ht) hch (tl.eT2_charge ht)
      have hp := congrArg tl.pick heq
      rw [tl.eA_pick hu, tl.eT2_pick ht] at hp
      simp at hp
    · have hch : BipCharge tl.L tl.T (tl.eA hu) (.inr t, false) :=
        ⟨ht, h, hhL, hht, op, h2 ▸ hy, h1 ▸ hx⟩
      have heq := tl.pick_eq_of_charge (tl.eA_mem hu) (tl.eT1_mem ht) hch (tl.eT1_charge ht)
      have hp := congrArg tl.pick heq
      rw [tl.eA_pick hu, tl.eT1_pick ht] at hp
      simp at hp
    · exact hxy (h1.symm.trans h2)

theorem eB_stop (tl : TightLone) {u : Fn} (hu : u ∈ tl.Q) {t : Fn} (ht : t ∈ tl.T)
    (hon : t (pr (tl.eB hu).1.val (tl.eB hu).2.val) = true) :
    ∃ h, Stop (cone tl.L t) (tl.eB hu).1.val (tl.eB hu).2.val h ∧ h.1 ≠ t := by
  have hv := cone_valid tl.hb.1 t
  have st := term_source (tl.hb.2.1 t ht)
  have offA := bip_term_off tl.hb tl.hptf ht (tl.eB hu).1
  have offB := bip_term_off tl.hb tl.hptf ht (tl.eB hu).2
  rcases cone_walk hv st offA offB hon with ⟨w, fw⟩ | ⟨h, sh⟩
  · exfalso
    have hwQ : w ∈ tl.Q := (tl.hQ w).mpr (fork_credit fw)
    have hch : BipCharge tl.L tl.T (tl.eB hu) (.inl w, false) := ⟨t, ht, hon, fw⟩
    have heq := tl.pick_eq_of_charge (tl.eB_mem hu) (tl.eA_mem hwQ) hch (tl.eA_charge hwQ)
    have hp := congrArg tl.pick heq
    rw [tl.eB_pick hu, tl.eA_pick hwQ] at hp
    simp at hp
  · refine ⟨h, sh, ?_⟩
    intro hht
    obtain ⟨_, _, _, _, hhK, op, _, _, x, y, rx, ry, hx, hy, hxy⟩ := sh
    have hhL := (cone_mem.mp hhK).1
    rcases rx with h1 | h1 <;> rcases ry with h2 | h2
    · exact hxy (h1.symm.trans h2)
    · have hch : BipCharge tl.L tl.T (tl.eB hu) (.inr t, false) :=
        ⟨ht, h, hhL, hht, op, h1 ▸ hx, h2 ▸ hy⟩
      have heq := tl.pick_eq_of_charge (tl.eB_mem hu) (tl.eT1_mem ht) hch (tl.eT1_charge ht)
      have hp := congrArg tl.pick heq
      rw [tl.eB_pick hu, tl.eT1_pick ht] at hp
      simp at hp
    · have hch : BipCharge tl.L tl.T (tl.eB hu) (.inr t, true) :=
        ⟨ht, h, hhL, hht, op, h2 ▸ hy, h1 ▸ hx⟩
      have heq := tl.pick_eq_of_charge (tl.eB_mem hu) (tl.eT2_mem ht) hch (tl.eT2_charge ht)
      have hp := congrArg tl.pick heq
      rw [tl.eB_pick hu, tl.eT2_pick ht] at hp
      simp at hp
    · exact hxy (h1.symm.trans h2)

theorem noncold_and_below (tl : TightLone) {e : Ent} (he : e ∈ tl.L) (hop : e.2.2.2 = true)
    {a : ℕ} (hot : e.1 (pt a) = true) :
    ∃ u ∈ tl.Q, Fork (cone tl.L e.1) a u ∧ Below u e.1 := by
  classical
  let K := cone tl.L e.1
  have hvK : Valid K := cone_valid tl.hr.1 e.1
  have heK : e ∈ K := cone_mem.mpr ⟨he, Relation.ReflTransGen.refl⟩
  have hne_ops : e.2.1 ≠ e.2.2.1 := red_operands_ne tl.hr e he
  have hhot_ops : e.2.1 (pt a) = true ∧ e.2.2.1 (pt a) = true := by
    rw [ent_eq tl.hr.1 he, hop] at hot
    simpa [bop] using hot
  have hne_one : ∀ w : Fn, Src K w → (∀ c : Bool, w ≠ fun _ => c) → w (fun _ => false) = false :=
    fun w sw hnc => src_zero_false_of_ne_one hvK sw (hnc true)
  have hsrc_nc : ∀ d ∈ K, ∀ c : Bool, d.2.1 ≠ (fun _ => c) ∧ d.2.2.1 ≠ (fun _ => c) :=
    fun d hd => red_no_const tl.hr d (cone_mem.mp hd).1
  let rest (D : Finset Fn) := K.toFinset.filter fun d => d.1 ∉ D
  have go (m : ℕ) (D : Finset Fn) (u : Fn) (hm : (rest D).card = m)
      (sd : Side a D) (hu : u ∈ D) (front : Frontier K D u) (heout : e.1 ∉ D) :
      ∃ v, Fork K a v ∧ ∀ y, v y = true → e.1 y = true := by
    induction m using Nat.strong_induction_on generalizing D u with
    | ind m ih =>
      by_cases multi : ∃ d ∈ K, ∃ d' ∈ K, d ≠ d' ∧ Reads d u ∧ Reads d' u
      · refine ⟨u, ⟨D, sd, hu, front, multi⟩, ?_⟩
        intro y huy
        apply compare_outside (D := D) (y := pt a) (z := y) _ K hvK _ e.1
          (Or.inr ⟨e, heK, rfl⟩) heout hot
        · intro f ht ho hf
          rcases ht with ⟨c, rfl⟩ | ⟨i, rfl⟩
          · exact hf
          · exfalso
            have hi : i = a := of_decide_eq_true hf
            exact ho (hi ▸ sd.1)
        · intro d hd ho
          right
          intro v hv rd _
          rw [front d hd ho v hv rd]
          exact huy
      ·
        have hnotboth : ¬ (e.2.1 ∈ D ∧ e.2.2.1 ∈ D) := by
          rintro ⟨h1, h2⟩
          exact hne_ops ((front e heK heout _ h1 (Or.inl rfl)).trans
            (front e heK heout _ h2 (Or.inr rfl)).symm)
        have hop_out : ∃ q : Fn, Src K q ∧ Reads e q ∧ q ∉ D ∧ q (pt a) = true ∧ q ≠ fun _ => true := by
          by_cases h1 : e.2.1 ∈ D
          · have h2 : e.2.2.1 ∉ D := fun h => hnotboth ⟨h1, h⟩
            exact ⟨e.2.2.1, source_operand hvK heK (Or.inr rfl), Or.inr rfl, h2, hhot_ops.2,
              (hsrc_nc e heK true).2⟩
          · exact ⟨e.2.1, source_operand hvK heK (Or.inl rfl), Or.inl rfl, h1, hhot_ops.1,
              (hsrc_nc e heK true).1⟩
        obtain ⟨q, sq, rq, hqout, hqhot, hqne1⟩ := hop_out
        have ex : ∃ d ∈ K, d.1 ∉ D ∧ Reads d u := by
          by_contra hn
          have away : Away a (fun _ => false) (pt a) := fun i hi => by simp [pt, hi]
          have hcut := cut_agree hvK sd.1 away (by
            intro d hd ho v hv rd
            exact (hn ⟨d, hd, ho, front d hd ho v hv rd ▸ rd⟩).elim) q sq hqout
          rw [src_zero_false_of_ne_one hvK sq hqne1, hqhot] at hcut
          contradiction
        obtain ⟨w, hwK, hwout, rwu⟩ := ex
        have unique : ∀ d ∈ K, Reads d u → d = w := fun d hd rd => by
          by_contra hne
          exact multi ⟨d, hd, w, hwK, hne, rd, rwu⟩
        have bar : Barrier K D w := fun d hd ho v hv rd =>
          unique d hd (front d hd ho v hv rd ▸ rd)
        have hwe : w ≠ e := by
          intro hweq
          have hsubq : ∀ d ∈ cone K q, d ∈ K := fun d hd => (cone_mem.mp hd).1
          have hbarq : ∀ d ∈ cone K q, d.1 ∉ D → ∀ v ∈ D, Reads d v → d.1 (fun _ => false) = d.1 (pt a) := by
            intro d hd ho v hv rd
            have hde : d = e := (bar d (hsubq d hd) ho v hv rd).trans hweq
            have hreq : Reaches tl.L e.1 q :=
              hde ▸ reaches_mono (fun x hx => (cone_mem.mp hx).1) (cone_mem.mp hd).2
            have hr1 := reach_rank tl.hr hreq
            have hr2 := link_rank tl.hr (show Link tl.L q e.1 from ⟨e, he, rq, rfl⟩)
            omega
          have away : Away a (fun _ => false) (pt a) := fun i hi => by simp [pt, hi]
          have hcut := cut_agree (cone_valid hvK q) sd.1 away hbarq q (term_source sq) hqout
          rw [src_zero_false_of_ne_one hvK sq hqne1, hqhot] at hcut
          contradiction
        have hwhot : w.1 (pt a) = true := by
          cases hw_a : w.1 (pt a)
          · exfalso
            have hwz : w.1 (fun _ => false) = false :=
              src_zero_false_of_ne_one hvK (Or.inr ⟨w, hwK, rfl⟩)
                (fun h1 => tl.hr.2.1 w (cone_mem.mp hwK).1 (Or.inl ⟨true, h1⟩))
            have away : Away a (fun _ => false) (pt a) := fun i hi => by simp [pt, hi]
            have hcut := cut_agree hvK sd.1 away (fun d hd ho v hv rd => by
              rw [bar d hd ho v hv rd, hwz, hw_a]) q sq hqout
            rw [src_zero_false_of_ne_one hvK sq hqne1, hqhot] at hcut
            contradiction
          · rfl
        let D' := insert w.1 D
        have hlt : (rest D').card < m := by
          rw [← hm]
          apply Finset.card_lt_card
          apply (Finset.ssubset_iff_of_subset ?_).2
          · exact ⟨w, by simp [rest, hwK, hwout], by simp [rest, D']⟩
          · intro d hd
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hd
            exact Finset.mem_filter.mpr ⟨h1, fun h => h2 (Finset.mem_insert_of_mem h)⟩
        have heout' : e.1 ∉ D' := by
          simp only [D', Finset.mem_insert, not_or]
          exact ⟨fun eq => hwe (output_unique tl.hr (cone_mem.mp hwK).1 he eq.symm), heout⟩
        refine ih _ hlt D' w.1 rfl ⟨Finset.mem_insert_of_mem sd.1, fun v hv => ?_⟩
          (Finset.mem_insert_self _ _) ?_ heout'
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hwhot
          · exact sd.2 v hv
        · intro d hd ho v hv rd
          rcases Finset.mem_insert.mp hv with rfl | hv
          · rfl
          · have eq := bar d hd (fun h => ho (Finset.mem_insert_of_mem h)) v hv rd
            exact (ho (eq ▸ Finset.mem_insert_self _ _)).elim
  have heout0 : e.1 ∉ ({Proj a} : Finset Fn) := by
    simp only [Finset.mem_singleton]
    exact fun eq => tl.hr.2.1 e he (Or.inr ⟨a, eq⟩)
  obtain ⟨u, hfork, hbel⟩ := go _ {Proj a} (Proj a) rfl
    ⟨Finset.mem_singleton_self _, fun f hf => by obtain rfl := Finset.mem_singleton.mp hf; simp [pt]⟩
    (Finset.mem_singleton_self _) (fun _ _ _ _ hd _ => Finset.mem_singleton.mp hd) heout0
  exact ⟨u, (tl.hQ u).mpr (fork_credit hfork), hfork, hbel⟩

theorem no_pure_and_gate (tl : TightLone) {e : Ent} (he : e ∈ tl.L) (hop : e.2.2.2 = true) :
    ¬ tl.PureA e.1 ∧ ¬ tl.PureB e.1 := by
  constructor
  · rintro ⟨⟨a, hsa, ha⟩, hnoB⟩
    obtain ⟨u, huQ, _, hbel⟩ := tl.noncold_and_below he hop ha
    obtain ⟨_, ⟨b, hsb, hb⟩⟩ := tl.q_both huQ
    exact hnoB ⟨b, hsb, hbel _ hb⟩
  · rintro ⟨⟨b, hsb, hb⟩, hnoA⟩
    obtain ⟨u, huQ, _, hbel⟩ := tl.noncold_and_below he hop hb
    obtain ⟨⟨a, hsa, ha⟩, _⟩ := tl.q_both huQ
    exact hnoA ⟨a, hsa, hbel _ ha⟩

theorem dead_gate_still_reconv_core (tl : TightLone) {z : Fn} (hz : z ∈ tl.Q)
    {t : Fn} (ht : t ∈ tl.T) {a b : Fin tl.N}
    (hon : t (pr a.val b.val) = true)
    (hfork : Fork (cone tl.L t) a.val z)
    {hs : Ent} (hstop : Stop (cone tl.L t) b.val a.val hs) (hne_t : hs.1 ≠ t)
    (hno_fork2 : ∀ w ∈ tl.Q, w ≠ z → w (pt a.val) = true →
      (∀ d : Fin tl.N, tl.side d = tl.side a → w (pt d.val) = true → t (pr d.val b.val) = true) → False)
    {g : Ent} (hg : g ∈ tl.L) (hdead : g.1 (pr a.val b.val) = false) :
    tl.c1 hz ≠ g ∧ tl.c2 hz ≠ g ∧
    ∃ x, Reaches (tl.L.filter fun d => decide (d ≠ g)) (tl.c1 hz).1 x ∧
         Reaches (tl.L.filter fun d => decide (d ≠ g)) (tl.c2 hz).1 x := by
  classical
  let K := cone tl.L t
  let Kg := K.filter fun d => decide (d ≠ g)
  let Lg := tl.L.filter fun d => decide (d ≠ g)
  have hvK : Valid K := cone_valid tl.hb.1 t
  have hKg_sub_Lg : ∀ d ∈ Kg, d ∈ Lg := fun d hd => by
    obtain ⟨hdK, hdg⟩ := List.mem_filter.mp hd
    exact List.mem_filter.mpr ⟨(cone_mem.mp hdK).1, hdg⟩
  obtain ⟨hc1K, hc2K, hreaders⟩ := tl.cone_readers_of_Q hz hfork
  have hrec := tl.c1_c2_reconv hz
  have hgz : g.1 (pt a.val) = false ∧ g.1 (pt b.val) = false := by
    have mg := mono_ent tl.hr.1 hg
    constructor
    · cases h : g.1 (pt a.val)
      · rfl
      · exact (Bool.false_ne_true (hdead.symm.trans (pair_mono_left mg _ _ h))).elim
    · cases h : g.1 (pt b.val)
      · rfl
      · exact (Bool.false_ne_true (hdead.symm.trans (pair_mono_right mg _ _ h))).elim
  have hg_agree : g.1 (pt b.val) = g.1 (pr a.val b.val) := hgz.2.trans hdead.symm
  suffices hmain : ∀ (e1 e2 : Ent),
      (e1 = tl.c1 hz ∧ e2 = tl.c2 hz) ∨ (e1 = tl.c2 hz ∧ e2 = tl.c1 hz) →
      (e1 ≠ g → ¬ Reaches Kg e1.1 t) →
      (e1 ≠ g → ∀ x, ¬ (Reaches Kg e1.1 x ∧ Reaches Kg e2.1 x)) → False by
    have hc1_ne : tl.c1 hz ≠ g := fun eq =>
      hmain (tl.c1 hz) (tl.c2 hz) (Or.inl ⟨rfl, rfl⟩) (fun h => (h eq).elim) (fun h => (h eq).elim)
    have hc2_ne : tl.c2 hz ≠ g := fun eq =>
      hmain (tl.c2 hz) (tl.c1 hz) (Or.inr ⟨rfl, rfl⟩) (fun h => (h eq).elim) (fun h => (h eq).elim)
    refine ⟨hc1_ne, hc2_ne, ?_⟩
    by_contra hno
    have hnoK : ∀ x, ¬ (Reaches Kg (tl.c1 hz).1 x ∧ Reaches Kg (tl.c2 hz).1 x) := fun x ⟨h1, h2⟩ =>
      hno ⟨x, reaches_mono hKg_sub_Lg h1, reaches_mono hKg_sub_Lg h2⟩
    by_cases h1t : Reaches Kg (tl.c1 hz).1 t
    · by_cases h2t : Reaches Kg (tl.c2 hz).1 t
      · exact hnoK t ⟨h1t, h2t⟩
      · exact hmain (tl.c2 hz) (tl.c1 hz) (Or.inr ⟨rfl, rfl⟩) (fun _ => h2t)
          (fun _ x ⟨p1, p2⟩ => hnoK x ⟨p2, p1⟩)
    · exact hmain (tl.c1 hz) (tl.c2 hz) (Or.inl ⟨rfl, rfl⟩) (fun _ => h1t)
        (fun _ x ⟨p1, p2⟩ => hnoK x ⟨p1, p2⟩)
  intro e1 e2 hor hno1t hno_meet
  have he1K : e1 ∈ K := hor.elim (fun h => h.1 ▸ hc1K) (fun h => h.1 ▸ hc2K)
  have he2K : e2 ∈ K := hor.elim (fun h => h.2 ▸ hc2K) (fun h => h.2 ▸ hc1K)
  have hne12 : e1 ≠ e2 := hor.elim (fun h => h.1 ▸ h.2 ▸ hrec.2.2.1) (fun h => h.1 ▸ h.2 ▸ hrec.2.2.1.symm)
  have hre1 : Reads e1 z := hor.elim (fun h => h.1 ▸ hrec.2.2.2.1) (fun h => h.1 ▸ hrec.2.2.2.2.1)
  have hre2 : Reads e2 z := hor.elim (fun h => h.2 ▸ hrec.2.2.2.2.1) (fun h => h.2 ▸ hrec.2.2.2.1)
  obtain ⟨Dz, sdz, hzin, fz, _⟩ := hfork
  let R1 : Finset Fn :=
    if e1 = g then ∅
    else (K.map Prod.fst).toFinset.filter fun w => Reaches Kg e1.1 w
  let D1 : Finset Fn := Dz ∪ R1
  have hR1_sub : ∀ w ∈ R1, e1 ≠ g ∧ Reaches Kg e1.1 w := by
    intro w hw
    by_cases h1g : e1 = g
    · simp [R1, h1g] at hw
    · simp only [R1, ite_eq_right h1g, Finset.mem_filter] at hw
      exact ⟨h1g, hw.2⟩
  have hD1_exit : ∀ d ∈ K, d.1 ∉ D1 → ∀ v ∈ D1, Reads d v → d = g ∨ d = e2 := by
    intro d hd ho v hv rd
    rcases Finset.mem_union.mp hv with hvz | hvr
    · have hv_eq : v = z := fz d hd (fun h => ho (Finset.mem_union_left _ h)) v hvz rd
      have hde : d = e1 ∨ d = e2 := by
        rcases hreaders d hd (hv_eq ▸ rd) with h | h <;> rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inr h
        · exact Or.inl h
      rcases hde with rfl | rfl
      · by_cases h1g : d = g
        · exact Or.inl h1g
        · exfalso
          apply ho
          apply Finset.mem_union_right
          simp only [R1, ite_eq_right h1g, Finset.mem_filter, List.mem_toFinset]
          exact ⟨List.mem_map.mpr ⟨d, hd, rfl⟩, Relation.ReflTransGen.refl⟩
      · exact Or.inr rfl
    · obtain ⟨h1g, hre⟩ := hR1_sub v hvr
      by_cases hdg : d = g
      · exact Or.inl hdg
      · exfalso
        apply ho
        apply Finset.mem_union_right
        simp only [R1, ite_eq_right h1g, Finset.mem_filter, List.mem_toFinset]
        have hdKg : d ∈ Kg := List.mem_filter.mpr ⟨hd, decide_eq_true hdg⟩
        exact ⟨List.mem_map.mpr ⟨d, hd, rfl⟩, hre.tail ⟨d, hdKg, rd, rfl⟩⟩
  have ht_out1 : t ∉ D1 := by
    intro hm
    rcases Finset.mem_union.mp hm with h | h
    · exact Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht a).symm.trans (sdz.2 _ h))
    · exact hno1t (hR1_sub t h).1 (hR1_sub t h).2
  have ha_in1 : Proj a.val ∈ D1 := Finset.mem_union_left _ sdz.1
  by_cases h2g : e2 = g
  ·
    have hcut := cut_agree hvK ha_in1 (pair_away a.val b.val) (by
      intro d hd ho v hv rd
      rcases hD1_exit d hd ho v hv rd with rfl | rfl
      · exact hg_agree
      · rw [h2g]; exact hg_agree) t (term_source (tl.hb.2.1 t ht)) ht_out1
    rw [bip_term_off tl.hb tl.hptf ht b, hon] at hcut
    contradiction
  have he2_out1 : e2.1 ∉ D1 := by
    intro hm
    rcases Finset.mem_union.mp hm with h | h
    ·
      have hpath : Reaches K e2.1 t := reaches_in_cone (cone_mem.mp he2K).2 Relation.ReflTransGen.refl
      have hstep : ∀ x y, Reaches K x y → x ∈ Dz → y ∉ Dz → ∃ d ∈ K, d.1 ∉ Dz ∧ ∃ v ∈ Dz, Reads d v ∧ rank tl.L x ≤ rank tl.L v := by
        intro x y hp
        induction hp with
        | refl => intro hx hy; exact (hy hx).elim
        | @tail p q hxp step ih =>
          intro hx hq
          by_cases hpD : p ∈ Dz
          · obtain ⟨d, hd, rd, rfl⟩ := step
            exact ⟨d, hd, hq, p, hpD, rd, reach_rank tl.hr (reaches_mono (fun w hw => (cone_mem.mp hw).1) hxp)⟩
          · exact ih hx hpD
      have htout : t ∉ Dz := fun h' => ht_out1 (Finset.mem_union_left _ h')
      obtain ⟨d, hd, ho, v, hv, rd, hle⟩ := hstep _ _ hpath h htout
      have hvz := fz d hd ho v hv rd
      have hlt := link_rank tl.hr (show Link tl.L z e2.1 from ⟨e2, (cone_mem.mp he2K).1, hre2, rfl⟩)
      rw [hvz] at hle
      omega
    · exact hno_meet (hR1_sub e2.1 h).1 e2.1 ⟨(hR1_sub e2.1 h).2, Relation.ReflTransGen.refl⟩
  let rest (D : Finset Fn) := K.toFinset.filter fun d => d.1 ∉ D
  have walk_step (m : ℕ) (D : Finset Fn) (u : Fn) (hm : (rest D).card = m)
      (hD1sub : D1 ⊆ D) (htout : t ∉ D) (hu_in : u ∈ D) (hu_hot : u (pt a.val) = true)
      (hu_reach : Reaches Kg e2.1 u) (hu_gt : rank tl.L z < rank tl.L u)
      (hfront : ∀ d ∈ K, d.1 ∉ D → ∀ v ∈ D, Reads d v → d = g ∨ v = u)
      (hno_R1 : ∀ w ∈ D, w ∈ D1 ∨ Reaches Kg e2.1 w)
      (hhot_new : ∀ w ∈ D, w ∉ D1 → w (pt a.val) = true) : False := by
    induction m using Nat.strong_induction_on generalizing D u with
    | ind m ih =>
      by_cases multi : ∃ d1 ∈ Kg, ∃ d2 ∈ Kg, d1 ≠ d2 ∧ Reads d1 u ∧ Reads d2 u
      · obtain ⟨d1, hd1, d2, hd2, hne, rd1, rd2⟩ := multi
        have hd1K := (List.mem_filter.mp hd1).1
        have hd2K := (List.mem_filter.mp hd2).1
        have huQ : u ∈ tl.Q := (tl.hQ u).mpr
          ⟨d1, (cone_mem.mp hd1K).1, d2, (cone_mem.mp hd2K).1, hne, rd1, rd2, t,
            (cone_mem.mp hd1K).2, (cone_mem.mp hd2K).2⟩
        have huz : u ≠ z := fun eq => by rw [eq] at hu_gt; omega
        apply hno_fork2 u huQ huz hu_hot
        intro d' _ hd'hot
        apply compare_outside (D := D) (y := pr a.val b.val) (z := pr d'.val b.val) _ K hvK _ t
          (term_source (tl.hb.2.1 t ht)) htout hon
        · intro f htr ho hf
          rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
          · exact hf
          · rcases of_decide_eq_true hf with ha' | hb'
            · exact (ho (hD1sub (ha' ▸ ha_in1))).elim
            · exact decide_eq_true (Or.inr hb')
        · intro d hd ho
          by_cases hdg : d = g
          · exact Or.inl (fun h => by rw [hdg, hdead] at h; exact (Bool.false_ne_true h).elim)
          · right
            intro v hv rd _
            have hvu : v = u := (hfront d hd ho v hv rd).resolve_left hdg
            exact pair_mono_left (src_mono hvK (source_operand hvK hd rd)) d'.val b.val (hvu.symm ▸ hd'hot)
      ·
        have ex : ∃ d ∈ Kg, d.1 ∉ D ∧ Reads d u := by
          by_contra hn
          have hcut := cut_agree hvK (hD1sub ha_in1) (pair_away a.val b.val) (by
            intro d hd ho v hv rd
            rcases hfront d hd ho v hv rd with rfl | rfl
            · exact hg_agree
            · by_cases hdg : d = g
              · rw [hdg]; exact hg_agree
              · exact (hn ⟨d, List.mem_filter.mpr ⟨hd, decide_eq_true hdg⟩, ho, rd⟩).elim)
            t (term_source (tl.hb.2.1 t ht)) htout
          rw [bip_term_off tl.hb tl.hptf ht b, hon] at hcut
          contradiction
        obtain ⟨w, hwKg, hwout, rwu⟩ := ex
        obtain ⟨hwK, hwg_dec⟩ := List.mem_filter.mp hwKg
        have hwg : w ≠ g := of_decide_eq_true hwg_dec
        have unique : ∀ d ∈ Kg, Reads d u → d = w := fun d hd rd => by
          by_contra hne
          exact multi ⟨d, hd, w, hwKg, hne, rd, rwu⟩
        have bar : ∀ d ∈ K, d.1 ∉ D → ∀ v ∈ D, Reads d v → d = g ∨ d = w := by
          intro d hd ho v hv rd
          by_cases hdg : d = g
          · exact Or.inl hdg
          · have hvu := (hfront d hd ho v hv rd).resolve_left hdg
            exact Or.inr (unique d (List.mem_filter.mpr ⟨hd, decide_eq_true hdg⟩) (hvu ▸ rd))
        cases warm : w.1 (pt a.val)
        case true =>
          let D' := insert w.1 D
          have hlt : (rest D').card < m := by
            rw [← hm]
            apply Finset.card_lt_card
            apply (Finset.ssubset_iff_of_subset ?_).2
            · exact ⟨w, by simp [rest, hwK, hwout], by simp [rest, D']⟩
            · intro d hd
              obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hd
              exact Finset.mem_filter.mpr ⟨h1, fun h => h2 (Finset.mem_insert_of_mem h)⟩
          have htout' : t ∉ D' := by
            simp only [D', Finset.mem_insert, not_or]
            exact ⟨fun eq => Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht a).symm.trans (eq ▸ warm)), htout⟩
          refine ih _ hlt D' w.1 rfl (hD1sub.trans (Finset.subset_insert _ _)) htout'
            (Finset.mem_insert_self _ _) warm (hu_reach.tail ⟨w, hwKg, rwu, rfl⟩)
            (hu_gt.trans (link_rank tl.hr ⟨w, (cone_mem.mp hwK).1, rwu, rfl⟩)) ?_ ?_ ?_
          · intro d hd ho v hv rd
            by_cases hdg : d = g
            · exact Or.inl hdg
            · rcases Finset.mem_insert.mp hv with rfl | hv
              · exact Or.inr rfl
              · have heq := (bar d hd (fun hm' => ho (Finset.mem_insert_of_mem hm')) v hv rd).resolve_left hdg
                exact (ho (heq ▸ Finset.mem_insert_self _ _)).elim
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact Or.inr (hu_reach.tail ⟨w, hwKg, rwu, rfl⟩)
            · exact hno_R1 x hx
          · intro x hx hx1
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact warm
            · exact hhot_new x hx hx1
        case false =>
          have hdiff : w.1 (pt b.val) ≠ w.1 (pr a.val b.val) := by
            intro hs_eq
            have hcut := cut_agree hvK (hD1sub ha_in1) (pair_away a.val b.val) (by
              intro d hd ho v hv rd
              rcases bar d hd ho v hv rd with rfl | rfl
              · exact hg_agree
              · exact hs_eq) t (term_source (tl.hb.2.1 t ht)) htout
            rw [bip_term_off tl.hb tl.hptf ht b, hon] at hcut
            contradiction
          obtain ⟨A, B, eqK⟩ := mem_split hwK
          have hvAB : Valid (A ++ w :: B) := eqK ▸ hvK
          obtain ⟨val, leftS, rightS⟩ := valid_mid A w B hvAB
          obtain ⟨r, sr, rr, opw⟩ : ∃ r, Src B r ∧ Reads w r ∧
              w.1 = fun y => bop w.2.2.2 (u y) (r y) := by
            rcases rwu with h | h
            · exact ⟨_, rightS, Or.inr rfl, by rw [val, h]⟩
            · exact ⟨_, leftS, Or.inl rfl, by rw [val, h]; funext y; exact bop_comm _ _ _⟩
          have hAnd : w.2.2.2 = true := by
            cases h : w.2.2.2
            · simp [opw, h, bop, hu_hot] at warm
            · rfl
          have hne_ur : u ≠ r := by
            intro h; simp [opw, hAnd, bop, ← h, hu_hot] at warm
          have hrout : r ∉ D := by
            intro hrin
            rcases hno_R1 r hrin with hr1 | hr2
            · rcases Finset.mem_union.mp hr1 with hrz | hrr1
              · have hrhot := sdz.2 r hrz
                simp [opw, hAnd, bop, hu_hot, hrhot] at warm
              · exact hno_meet (hR1_sub r hrr1).1 w.1 ⟨(hR1_sub r hrr1).2.tail ⟨w, hwKg, rr, rfl⟩,
                  hu_reach.tail ⟨w, hwKg, rwu, rfl⟩⟩
            · have hrhot := hhot_new r hrin (by
                intro hr1
                rcases Finset.mem_union.mp hr1 with hrz | hrr1
                · have := sdz.2 r hrz; simp [opw, hAnd, bop, hu_hot, this] at warm
                · exact hno_meet (hR1_sub r hrr1).1 w.1 ⟨(hR1_sub r hrr1).2.tail ⟨w, hwKg, rr, rfl⟩,
                    hu_reach.tail ⟨w, hwKg, rwu, rfl⟩⟩)
              simp [opw, hAnd, bop, hu_hot, hrhot] at warm
          have hsame_r : r (pt b.val) = r (pr a.val b.val) := by
            apply cut_agree (valid_append A (w :: B) hvAB).1 (hD1sub ha_in1) (pair_away a.val b.val)
              _ r sr hrout
            intro d hd ho v hv rd
            have hdK : d ∈ K := by rw [eqK]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hd)
            rcases bar d hdK ho v hv rd with rfl | rfl
            · exact hg_agree
            · exfalso
              have hredK : Red K := by
                refine ⟨hvK, fun x hx => tl.hr.2.1 x (cone_mem.mp hx).1, ?_⟩
                exact tl.hr.2.2.sublist (List.filter_sublist.map Prod.fst)
              have hredwB : Red (d :: B) := red_append (eqK ▸ hredK)
              exact red_new hredwB (Or.inr ⟨d, hd, rfl⟩)
          have hrb : r (pt b.val) = true := by
            cases h : r (pt b.val)
            · have h' := hsame_r.symm.trans h
              simp [opw, hAnd, h, h', bop] at hdiff
            · rfl
          have hwb : w.1 (pt b.val) = false := by
            cases h : w.1 (pt b.val)
            · rfl
            · exact (hdiff (h.trans (pair_mono_right (mono_ent hvK hwK) _ _ h).symm)).elim
          obtain ⟨Ds, sds, _, bars, hhsK, _, offBs, _⟩ := hstop
          have hrcold : r (pt a.val) = false := by simpa [opw, hAnd, bop, hu_hot] using warm
          have hrz : r (fun _ => false) = false := by
            cases hh : r (fun _ => false)
            · rfl
            · have := src_mono hvK (source_operand hvK hwK rr) _ (pt a.val) (by simp) hh
              simp [hrcold] at this
          have hsz : hs.1 (fun _ => false) = false := by
            cases hh : hs.1 (fun _ => false)
            · rfl
            · have := mono_ent hvK hhsK _ (pt b.val) (by simp) hh
              simp [offBs] at this
          have hr_inS : r ∈ Ds := by
            by_contra hoS
            have awayB : Away b.val (fun _ => false) (pt b.val) := fun i hi => by simp [pt, hi]
            have hcut := cut_agree hvK sds.1 awayB
              (fun d hd ho v hv rd => bars d hd ho v hv rd ▸ hsz.trans offBs.symm)
              r (source_operand hvK hwK rr) hoS
            rw [hrz, hrb] at hcut
            contradiction
          have hwhs : w = hs := bars w hwK (fun h => Bool.false_ne_true (hwb.symm.trans (sds.2 _ h))) r hr_inS rr
          subst hwhs
          have hbel : Below w.1 t := by
            intro y hwy
            have htoutU : t ∉ D ∪ Ds := by
              intro h
              rcases Finset.mem_union.mp h with h | h
              · exact htout h
              · exact Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht b).symm.trans (sds.2 _ h))
            apply compare_outside (D := D ∪ Ds) (y := pr a.val b.val) (z := y) _ K hvK _ t
              (term_source (tl.hb.2.1 t ht)) htoutU hon
            · intro f htr ho hf
              rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
              · exact hf
              · rcases of_decide_eq_true hf with ha' | hb'
                · exact (ho (Finset.mem_union_left _ (hD1sub (ha' ▸ ha_in1)))).elim
                · exact (ho (Finset.mem_union_right _ (hb' ▸ sds.1))).elim
            · intro d hd ho
              by_cases hdw : d = w
              · exact Or.inl (fun _ => hdw ▸ hwy)
              by_cases hdg : d = g
              · exact Or.inl (fun h => by rw [hdg, hdead] at h; exact (Bool.false_ne_true h).elim)
              · right
                intro v hv rd _
                rcases Finset.mem_union.mp hv with hvD | hvS
                · exact (hdw ((bar d hd (fun hm' => ho (Finset.mem_union_left _ hm')) v hvD rd).resolve_left hdg)).elim
                · exact (hdw (bars d hd (fun hm' => ho (Finset.mem_union_right _ hm')) v hvS rd)).elim
          have hsink : ∀ v, ¬ Link tl.L w.1 v :=
            fun _ => safe_sink tl.hb (le_of_eq tl.hLT_eq) tl.hbest (fun y hy => (tl.hb.2.2 y).2 ⟨t, ht, hbel y hy⟩)
          exact hne_t (sink_reach hsink (cone_mem.mp hwK).2)
  cases he2a : e2.1 (pt a.val)
  case true =>
    have htout2 : t ∉ insert e2.1 D1 := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun eq => Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht a).symm.trans (eq ▸ he2a)), ht_out1⟩
    refine walk_step _ (insert e2.1 D1) e2.1 rfl (Finset.subset_insert _ _) htout2
      (Finset.mem_insert_self _ _) he2a Relation.ReflTransGen.refl
      (link_rank tl.hr ⟨e2, (cone_mem.mp he2K).1, hre2, rfl⟩) ?_ ?_ ?_
    · intro d hd ho v hv rd
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Or.inr rfl
      · rcases hD1_exit d hd (fun hm' => ho (Finset.mem_insert_of_mem hm')) v hv rd with rfl | rfl
        · exact Or.inl rfl
        · exact (ho (Finset.mem_insert_self _ _)).elim
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inr Relation.ReflTransGen.refl
      · exact Or.inl hw
    · intro w hw hw1
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact he2a
      · exact (hw1 hw).elim
  case false =>
    have hdiff : e2.1 (pt b.val) ≠ e2.1 (pr a.val b.val) := by
      intro hs_eq
      have hcut := cut_agree hvK ha_in1 (pair_away a.val b.val) (by
        intro d hd ho v hv rd
        rcases hD1_exit d hd ho v hv rd with rfl | rfl
        · exact hg_agree
        · exact hs_eq) t (term_source (tl.hb.2.1 t ht)) ht_out1
      rw [bip_term_off tl.hb tl.hptf ht b, hon] at hcut
      contradiction
    obtain ⟨A, B, eqK⟩ := mem_split he2K
    have hvAB : Valid (A ++ e2 :: B) := eqK ▸ hvK
    obtain ⟨val, leftS, rightS⟩ := valid_mid A e2 B hvAB
    obtain ⟨r, sr, rr, ope2⟩ : ∃ r, Src B r ∧ Reads e2 r ∧
        e2.1 = fun y => bop e2.2.2.2 (z y) (r y) := by
      rcases hre2 with h | h
      · exact ⟨_, rightS, Or.inr rfl, by rw [val, h]⟩
      · exact ⟨_, leftS, Or.inl rfl, by rw [val, h]; funext y; exact bop_comm _ _ _⟩
    have hz_hot : z (pt a.val) = true := sdz.2 z hzin
    have hAnd : e2.2.2.2 = true := by
      cases h : e2.2.2.2
      · simp [ope2, h, bop, hz_hot] at he2a
      · rfl
    have hrout : r ∉ D1 := by
      intro hrin
      rcases Finset.mem_union.mp hrin with hrz | hrr1
      · have hrhot := sdz.2 r hrz
        simp [ope2, hAnd, bop, hz_hot, hrhot] at he2a
      · have he2Kg : e2 ∈ Kg := List.mem_filter.mpr ⟨he2K, decide_eq_true h2g⟩
        exact hno_meet (hR1_sub r hrr1).1 e2.1 ⟨(hR1_sub r hrr1).2.tail ⟨e2, he2Kg, rr, rfl⟩, Relation.ReflTransGen.refl⟩
    have hsame_r : r (pt b.val) = r (pr a.val b.val) := by
      apply cut_agree (valid_append A (e2 :: B) hvAB).1 ha_in1 (pair_away a.val b.val) _ r sr hrout
      intro d hd ho v hv rd
      have hdK : d ∈ K := by rw [eqK]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hd)
      rcases hD1_exit d hdK ho v hv rd with rfl | rfl
      · exact hg_agree
      · exfalso
        have hredK : Red K := ⟨hvK, fun x hx => tl.hr.2.1 x (cone_mem.mp hx).1,
          tl.hr.2.2.sublist (List.filter_sublist.map Prod.fst)⟩
        exact red_new (red_append (eqK ▸ hredK)) (Or.inr ⟨d, hd, rfl⟩)
    have hrb : r (pt b.val) = true := by
      cases h : r (pt b.val)
      · have h' := hsame_r.symm.trans h; simp [ope2, hAnd, h, h', bop] at hdiff
      · rfl
    have he2b : e2.1 (pt b.val) = false := by
      cases h : e2.1 (pt b.val)
      · rfl
      · exact (hdiff (h.trans (pair_mono_right (mono_ent hvK he2K) _ _ h).symm)).elim
    obtain ⟨Ds, sds, _, bars, hhsK, _, offBs, _⟩ := hstop
    have hrcold : r (pt a.val) = false := by simpa [ope2, hAnd, bop, hz_hot] using he2a
    have hrz : r (fun _ => false) = false := by
      cases hh : r (fun _ => false)
      · rfl
      · have := src_mono hvK (source_operand hvK he2K rr) _ (pt a.val) (by simp) hh
        simp [hrcold] at this
    have hsz : hs.1 (fun _ => false) = false := by
      cases hh : hs.1 (fun _ => false)
      · rfl
      · have := mono_ent hvK hhsK _ (pt b.val) (by simp) hh
        simp [offBs] at this
    have hr_inS : r ∈ Ds := by
      by_contra hoS
      have awayB : Away b.val (fun _ => false) (pt b.val) := fun i hi => by simp [pt, hi]
      have hcut := cut_agree hvK sds.1 awayB
        (fun d hd ho v hv rd => bars d hd ho v hv rd ▸ hsz.trans offBs.symm)
        r (source_operand hvK he2K rr) hoS
      rw [hrz, hrb] at hcut
      contradiction
    have he2hs : e2 = hs := bars e2 he2K (fun h => Bool.false_ne_true (he2b.symm.trans (sds.2 _ h))) r hr_inS rr
    subst he2hs
    have hbel : Below e2.1 t := by
      intro y hwy
      have htoutU : t ∉ D1 ∪ Ds := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · exact ht_out1 h
        · exact Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht b).symm.trans (sds.2 _ h))
      apply compare_outside (D := D1 ∪ Ds) (y := pr a.val b.val) (z := y) _ K hvK _ t
        (term_source (tl.hb.2.1 t ht)) htoutU hon
      · intro f htr ho hf
        rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
        · exact hf
        · rcases of_decide_eq_true hf with ha' | hb'
          · exact (ho (Finset.mem_union_left _ (ha' ▸ ha_in1))).elim
          · exact (ho (Finset.mem_union_right _ (hb' ▸ sds.1))).elim
      · intro d hd ho
        by_cases hdw : d = e2
        · exact Or.inl (fun _ => hdw ▸ hwy)
        by_cases hdg : d = g
        · exact Or.inl (fun h => by rw [hdg, hdead] at h; exact (Bool.false_ne_true h).elim)
        · right
          intro v hv rd _
          rcases Finset.mem_union.mp hv with hvD | hvS
          · exact (hdw ((hD1_exit d hd (fun hm' => ho (Finset.mem_union_left _ hm')) v hvD rd).resolve_left hdg)).elim
          · exact (hdw (bars d hd (fun hm' => ho (Finset.mem_union_right _ hm')) v hvS rd)).elim
    have hsink : ∀ v, ¬ Link tl.L e2.1 v :=
      fun _ => safe_sink tl.hb (le_of_eq tl.hLT_eq) tl.hbest (fun y hy => (tl.hb.2.2 y).2 ⟨t, ht, hbel y hy⟩)
    exact hne_t (sink_reach hsink (cone_mem.mp he2K).2)

theorem dead_gate_still_reconv_A (tl : TightLone) {z : Fn} (hz : z ∈ tl.Q)
    {t : Fn} (ht : t ∈ tl.T) (hon : t (pr (tl.eA hz).1.val (tl.eA hz).2.val) = true)
    (hfork : Fork (cone tl.L t) (tl.eA hz).1.val z)
    {g : Ent} (hg : g ∈ tl.L) (hdead : g.1 (pr (tl.eA hz).1.val (tl.eA hz).2.val) = false) :
    tl.c1 hz ≠ g ∧ tl.c2 hz ≠ g ∧
    ∃ x, Reaches (tl.L.filter fun d => decide (d ≠ g)) (tl.c1 hz).1 x ∧
         Reaches (tl.L.filter fun d => decide (d ≠ g)) (tl.c2 hz).1 x := by
  obtain ⟨hs, hstop, hne_t⟩ := tl.eA_stop hz ht hon
  refine tl.dead_gate_still_reconv_core hz ht hon hfork hstop hne_t ?_ hg hdead
  intro w hw hne hhot hall
  have hokz := tl.hMok _ (tl.eA_mem hz)
  have hokw := tl.hMok _ (tl.eA_mem hw)
  have hne_e : tl.eA hz ≠ tl.eA hw := by
    intro eq; have := congrArg tl.pick eq; rw [tl.eA_pick hz, tl.eA_pick hw] at this; simp [hne.symm] at this
  have hap := tl.hMap _ (tl.eA_mem hz) _ (tl.eA_mem hw) hne_e
  obtain ⟨tw, htw, onw, forkw⟩ := tl.eA_charge hw
  have hadj1 : tl.K.Adj (tl.eA hw).1 (tl.eA hz).2 :=
    bip_term_edge tl.hb tl.hptf ht (by rw [hokw.1, hokz.2.1]; decide)
      (hall (tl.eA hw).1 (by rw [hokw.1, hokz.1]) (fork_hot forkw))
  have hadj2 : tl.K.Adj (tl.eA hz).1 (tl.eA hw).2 :=
    bip_term_edge tl.hb tl.hptf htw (by rw [hokz.1, hokw.2.1]; decide)
      (fork_transfer (cone_valid tl.hb.1 tw) (term_source (tl.hb.2.1 tw htw))
        (bip_term_off tl.hb tl.hptf htw (tl.eA hw).1) onw forkw hhot)
  exact cross_cycle tl.hf hap hokz.2.2 hokw.2.2 hadj1 hadj2

theorem dead_gate_still_reconv_B (tl : TightLone) {z : Fn} (hz : z ∈ tl.Q)
    {t : Fn} (ht : t ∈ tl.T) (hon : t (pr (tl.eB hz).1.val (tl.eB hz).2.val) = true)
    (hfork : Fork (cone tl.L t) (tl.eB hz).2.val z)
    {g : Ent} (hg : g ∈ tl.L) (hdead : g.1 (pr (tl.eB hz).1.val (tl.eB hz).2.val) = false) :
    tl.c1 hz ≠ g ∧ tl.c2 hz ≠ g ∧
    ∃ x, Reaches (tl.L.filter fun d => decide (d ≠ g)) (tl.c1 hz).1 x ∧
         Reaches (tl.L.filter fun d => decide (d ≠ g)) (tl.c2 hz).1 x := by
  obtain ⟨hs, hstop, hne_t⟩ := tl.eB_stop hz ht hon
  refine tl.dead_gate_still_reconv_core hz ht (pair_comm _ _ ▸ hon) hfork hstop hne_t ?_ hg (pair_comm _ _ ▸ hdead)
  intro w hw hne hhot hall
  have hokz := tl.hMok _ (tl.eB_mem hz)
  have hokw := tl.hMok _ (tl.eB_mem hw)
  have hne_e : tl.eB hz ≠ tl.eB hw := by
    intro eq; have := congrArg tl.pick eq; rw [tl.eB_pick hz, tl.eB_pick hw] at this; simp [hne.symm] at this
  have hap := tl.hMap _ (tl.eB_mem hz) _ (tl.eB_mem hw) hne_e
  obtain ⟨tw, htw, onw, forkw⟩ := tl.eB_charge hw
  have hadj1 : tl.K.Adj (tl.eB hz).1 (tl.eB hw).2 :=
    (bip_term_edge tl.hb tl.hptf ht (by rw [hokw.2.1, hokz.1]; decide)
      (hall (tl.eB hw).2 (by rw [hokw.2.1, hokz.2.1]) (fork_hot forkw))).symm
  have hadj2 : tl.K.Adj (tl.eB hw).1 (tl.eB hz).2 :=
    (bip_term_edge tl.hb tl.hptf htw (by rw [hokz.2.1, hokw.1]; decide)
      (fork_transfer (cone_valid tl.hb.1 tw) (term_source (tl.hb.2.1 tw htw))
        (bip_term_off tl.hb tl.hptf htw (tl.eB hw).2) (pair_comm _ _ ▸ onw) forkw hhot)).symm
  exact cross_cycle tl.hf hap hokz.2.2 hokw.2.2 hadj2 hadj1

theorem gate_cannot_dominate_pair (tl : TightLone) {e : Ent} (_he : e ∈ tl.L) (_he_notQ : e.1 ∉ tl.Q)
    {t : Fn} (ht : t ∈ tl.T) {a b : Fin tl.N} (hon : t (pr a.val b.val) = true)
    (_he_ne_t : e.1 ≠ t)
    {D : Finset Fn} (haD : Proj a.val ∈ D) (hbD : Proj b.val ∈ D) (htD : t ∉ D) (heD : e.1 ∈ D)
    (hfront : Frontier (cone tl.L t) D e.1) : False := by
  classical
  let K := cone tl.L t
  have hvK : Valid K := cone_valid tl.hb.1 t
  have hst : Src K t := term_source (tl.hb.2.1 t ht)
  obtain ⟨wt, hwtL, ewt, op, _, _, _, _⟩ := tl.term_gate ht
  have hwtK : wt ∈ K := cone_mem.mpr ⟨hwtL, ewt ▸ Relation.ReflTransGen.refl⟩
  let rest (S : Finset Fn) := K.toFinset.filter fun d => d.1 ∉ S
  have go (m : ℕ) (S : Finset Fn) (u : Fn) (hm : (rest S).card = m)
      (hDsub : D ⊆ S) (htout : t ∉ S) (huS : u ∈ S) (hfrontS : Frontier K S u) : False := by
    induction m using Nat.strong_induction_on generalizing S u with
    | ind m ih =>
      by_cases multi : ∃ d1 ∈ K, ∃ d2 ∈ K, d1 ≠ d2 ∧ Reads d1 u ∧ Reads d2 u
      · obtain ⟨d1, hd1, d2, hd2, hne, rd1, rd2⟩ := multi
        have huQ : u ∈ tl.Q := (tl.hQ u).mpr
          ⟨d1, (cone_mem.mp hd1).1, d2, (cone_mem.mp hd2).1, hne, rd1, rd2, t,
            (cone_mem.mp hd1).2, (cone_mem.mp hd2).2⟩
        obtain ⟨⟨x, _, hux⟩, _⟩ := tl.q_both huQ
        have hton : t (pt x.val) = true := by
          apply compare_outside (D := S) (y := pr a.val b.val) (z := pt x.val) _ K hvK _ t hst htout hon
          · intro f htr ho hf
            rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
            · exact hf
            · rcases of_decide_eq_true hf with ha' | hb'
              · exact (ho (hDsub (ha' ▸ haD))).elim
              · exact (ho (hDsub (hb' ▸ hbD))).elim
          · intro d hd ho
            right
            intro v hv rd _
            rw [hfrontS d hd ho v hv rd]
            exact hux
        rw [bip_term_off tl.hb tl.hptf ht x] at hton
        exact Bool.false_ne_true hton
      ·
        have ex : ∃ d ∈ K, d.1 ∉ S ∧ Reads d u := by
          by_contra hn
          have hcut := agree_outside (D := S) (y := fun _ => false) (z := pr a.val b.val) (by
            intro f htr ho
            rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
            · rfl
            · simp only [pr]
              have hia : i ≠ a.val := fun eq => ho (hDsub (eq ▸ haD))
              have hib : i ≠ b.val := fun eq => ho (hDsub (eq ▸ hbD))
              simp [hia, hib]) K hvK (by
            intro d hd ho
            right
            refine ⟨fun h1 => (hn ⟨d, hd, ho, hfrontS d hd ho _ h1 (Or.inl rfl) ▸ Or.inl rfl⟩).elim,
                    fun h2 => (hn ⟨d, hd, ho, hfrontS d hd ho _ h2 (Or.inr rfl) ▸ Or.inr rfl⟩).elim⟩)
            t hst htout
          have htz : t (fun _ => false) = false :=
            src_zero_false_of_ne_one hvK hst (fun h1 => by
              have := congrFun h1 (pt a.val); rw [bip_term_off tl.hb tl.hptf ht a] at this; exact Bool.false_ne_true this)
          rw [htz, hon] at hcut
          contradiction
        obtain ⟨w, hwK, hwout, rwu⟩ := ex
        have unique : ∀ d ∈ K, Reads d u → d = w := fun d hd rd => by
          by_contra hne; exact multi ⟨d, hd, w, hwK, hne, rd, rwu⟩
        have bar : Barrier K S w := fun d hd ho v hv rd =>
          unique d hd (hfrontS d hd ho v hv rd ▸ rd)
        by_cases hwt_eq : w.1 = t
        ·
          obtain rfl := output_unique tl.hr (cone_mem.mp hwK).1 hwtL (hwt_eq.trans ewt.symm)
          obtain ⟨v, rv, hne_uv⟩ : ∃ v, Reads w v ∧ v ≠ u := by
            rcases rwu with h | h
            · exact ⟨w.2.2.1, Or.inr rfl, (h ▸ red_operands_ne tl.hr w hwtL).symm⟩
            · exact ⟨w.2.1, Or.inl rfl, h ▸ red_operands_ne tl.hr w hwtL⟩
          have hvout : v ∉ S := fun hvS => hne_uv (hfrontS w hwK hwout v hvS rv)
          have hveq : v (fun _ => false) = v (pr a.val b.val) := by
            apply agree_outside (D := S) (y := fun _ => false) (z := pr a.val b.val) (by
              intro f htr ho
              rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
              · rfl
              · simp only [pr]
                have hia : i ≠ a.val := fun eq => ho (hDsub (eq ▸ haD))
                have hib : i ≠ b.val := fun eq => ho (hDsub (eq ▸ hbD))
                simp [hia, hib]) (cone K v) (cone_valid hvK v) (by
              intro d hd ho
              have hdK := (cone_mem.mp hd).1
              have hno_in (x : Fn) (hxS : x ∈ S) (rdx : Reads d x) : False := by
                have hdw : d = w := bar d hdK ho x hxS rdx
                have hreq : Reaches tl.L w.1 v :=
                  hdw ▸ reaches_mono (fun y hy => (cone_mem.mp hy).1) (cone_mem.mp hd).2
                have hr1 := reach_rank tl.hr hreq
                have hr2 := link_rank tl.hr (show Link tl.L v w.1 from ⟨w, hwtL, rv, rfl⟩)
                omega
              exact Or.inr ⟨fun h1 => (hno_in _ h1 (Or.inl rfl)).elim,
                            fun h2 => (hno_in _ h2 (Or.inr rfl)).elim⟩)
              v (term_source (source_operand hvK hwK rv)) hvout
          have hvz : v (fun _ => false) = false := by
            apply src_zero_false_of_ne_one tl.hr.1 (source_operand tl.hr.1 hwtL rv)
            rcases rv with rfl | rfl
            · exact (red_no_const tl.hr w hwtL true).1
            · exact (red_no_const tl.hr w hwtL true).2
          have hvon : v (pr a.val b.val) = true := by
            have h1 := congrFun ewt.symm (pr a.val b.val)
            rw [h1, ent_eq tl.hr.1 hwtL, op] at hon
            simp only [bop, ite_true, Bool.and_eq_true] at hon
            rcases rv with rfl | rfl
            · exact hon.1
            · exact hon.2
          rw [hvz, hvon] at hveq
          contradiction
        · let S' := insert w.1 S
          have hlt : (rest S').card < m := by
            rw [← hm]
            apply Finset.card_lt_card
            apply (Finset.ssubset_iff_of_subset ?_).2
            · exact ⟨w, by simp [rest, hwK, hwout], by simp [rest, S']⟩
            · intro d hd
              obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hd
              exact Finset.mem_filter.mpr ⟨h1, fun h => h2 (Finset.mem_insert_of_mem h)⟩
          have htout' : t ∉ S' := by
            simp only [S', Finset.mem_insert, not_or]
            exact ⟨fun eq => hwt_eq eq.symm, htout⟩
          refine ih _ hlt S' w.1 rfl (hDsub.trans (Finset.subset_insert _ _)) htout'
            (Finset.mem_insert_self _ _) ?_
          intro d hd ho v hv rd
          rcases Finset.mem_insert.mp hv with rfl | hv
          · rfl
          · have eq := bar d hd (fun hm' => ho (Finset.mem_insert_of_mem hm')) v hv rd
            exact (ho (eq ▸ Finset.mem_insert_self _ _)).elim
  exact go _ D e.1 rfl (Finset.Subset.refl _) htD heD hfront

theorem pureA_chain (tl : TightLone)
    (hdeg1 : ∀ w : Fn, tl.PureA w → ∀ d1 ∈ tl.L, ∀ d2 ∈ tl.L, Reads d1 w → Reads d2 w → d1 = d2)
    (a : Fin tl.N) (hsa : tl.side a = false) :
    ∃ (D : Finset Fn) (p : Fn) (e : Ent),
      Side a.val D ∧ (∀ x ∈ D, tl.PureA x) ∧ p ∈ D ∧
      e ∈ tl.L ∧ e.1 ∉ D ∧ Reads e p ∧ ¬ tl.PureA e.1 ∧ Barrier tl.L D e := by
  classical
  have hPa : tl.PureA (Proj a.val) := by
    refine ⟨⟨a, hsa, by simp [Proj, pt]⟩, ?_⟩
    rintro ⟨b, hsb, hb⟩
    have hab : a.val = b.val := of_decide_eq_true hb
    have : b = a := Fin.ext hab.symm
    rw [this, hsa] at hsb; contradiction
  have ha_active : ∃ b : Fin tl.N, tl.K.Adj a b := by
    have h2N := tl.h2N
    let c : Fin tl.N := if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hac : a ≠ c := by
      intro h; have := congrArg Fin.val h; by_cases ha0 : a.val = 0 <;> simp [c, ha0] at this
    have hreach := tl.hconn a c
    have hact_of : ∀ x y : Fin tl.N, GReach tl.K x y → x ≠ y → ∃ b, tl.K.Adj x b := by
      intro x y hr hxy
      cases hr using Relation.ReflTransGen.head_induction_on with
      | refl => exact (hxy rfl).elim
      | head hab _ _ => exact ⟨_, hab⟩
    exact hact_of a c hreach hac
  obtain ⟨b0, hab0⟩ := ha_active
  obtain ⟨t0, ht0, ht0_on⟩ := bip_bundle_term tl.hb tl.hptf (tl.hbip a b0 hab0) hab0
  let rest (D : Finset Fn) := tl.L.toFinset.filter fun d => d.1 ∉ D
  have go (m : ℕ) (D : Finset Fn) (u : Fn) (hm : (rest D).card = m)
      (sd : Side a.val D) (hpure : ∀ x ∈ D, tl.PureA x) (huD : u ∈ D)
      (front : Frontier tl.L D u) :
      ∃ (D' : Finset Fn) (p : Fn) (e : Ent),
        Side a.val D' ∧ (∀ x ∈ D', tl.PureA x) ∧ p ∈ D' ∧
        e ∈ tl.L ∧ e.1 ∉ D' ∧ Reads e p ∧ ¬ tl.PureA e.1 ∧ Barrier tl.L D' e := by
    induction m using Nat.strong_induction_on generalizing D u with
    | ind m ih =>
      have ht0_out : t0 ∉ D := fun hm' =>
        Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht0 a).symm.trans (sd.2 _ hm'))
      have ex : ∃ d ∈ tl.L, d.1 ∉ D ∧ Reads d u := by
        by_contra hn
        have hcut := cut_agree tl.hr.1 sd.1 (pair_away a.val b0.val) (by
          intro d hd ho v hv rd
          exact (hn ⟨d, hd, ho, front d hd ho v hv rd ▸ rd⟩).elim) t0 (tl.hb.2.1 t0 ht0) ht0_out
        rw [bip_term_off tl.hb tl.hptf ht0 b0, ht0_on] at hcut
        contradiction
      obtain ⟨w, hwL, hwout, rwu⟩ := ex
      have unique : ∀ d ∈ tl.L, Reads d u → d = w :=
        fun d hd rd => hdeg1 u (hpure u huD) d hd w hwL rd rwu
      have bar : Barrier tl.L D w := fun d hd ho v hv rd =>
        unique d hd (front d hd ho v hv rd ▸ rd)
      by_cases hwp : tl.PureA w.1
      · have hwhot : w.1 (pt a.val) = true := by
          have hwop : w.2.2.2 = false := by
            cases h : w.2.2.2
            · rfl
            · exact ((tl.no_pure_and_gate hwL h).1 hwp).elim
          rw [ent_eq tl.hr.1 hwL, hwop]
          rcases rwu with h | h <;> simp [bop, h, sd.2 u huD]
        let D' := insert w.1 D
        have hlt : (rest D').card < m := by
          rw [← hm]
          apply Finset.card_lt_card
          apply (Finset.ssubset_iff_of_subset ?_).2
          · exact ⟨w, by simp [rest, hwL, hwout], by simp [rest, D']⟩
          · intro d hd
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hd
            exact Finset.mem_filter.mpr ⟨h1, fun h => h2 (Finset.mem_insert_of_mem h)⟩
        refine ih _ hlt D' w.1 rfl ⟨Finset.mem_insert_of_mem sd.1, fun v hv => ?_⟩
          (fun x hx => ?_) (Finset.mem_insert_self _ _) ?_
        · rcases Finset.mem_insert.mp hv with rfl | hv; exact hwhot; exact sd.2 v hv
        · rcases Finset.mem_insert.mp hx with rfl | hx; exact hwp; exact hpure x hx
        · intro d hd ho v hv rd
          rcases Finset.mem_insert.mp hv with rfl | hv
          · rfl
          · exact (ho (bar d hd (fun hm' => ho (Finset.mem_insert_of_mem hm')) v hv rd ▸
              Finset.mem_insert_self _ _)).elim
      · exact ⟨D, u, w, sd, hpure, huD, hwL, hwout, rwu, hwp, bar⟩
  exact go _ {Proj a.val} (Proj a.val) rfl
    ⟨Finset.mem_singleton_self _, fun f hf => by obtain rfl := Finset.mem_singleton.mp hf; simp [Proj, pt]⟩
    (fun x hx => by obtain rfl := Finset.mem_singleton.mp hx; exact hPa)
    (Finset.mem_singleton_self _)
    (fun _ _ _ _ hd _ => Finset.mem_singleton.mp hd)

theorem pureA_mem_chain (tl : TightLone) {a : Fin tl.N} {D : Finset Fn} {e : Ent}
    (sd : Side a.val D) (heL : e ∈ tl.L) (hnotP : ¬ tl.PureA e.1) (hbar : Barrier tl.L D e)
    {w : Fn} (hwV : w ∈ tl.V_verts) (hwP : tl.PureA w) (hwhot : w (pt a.val) = true) :
    w ∈ D := by
  by_contra hwout
  cases hea : e.1 (pt a.val)
  · have hez : e.1 (fun _ => false) = false :=
      tl.V_verts_zero_false (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, heL, rfl⟩)))
    have away : Away a.val (fun _ => false) (pt a.val) := fun i hi => by simp [pt, hi]
    have hcut := cut_agree tl.hr.1 sd.1 away (fun d hd ho v hv rd => by
      rw [hbar d hd ho v hv rd, hez, hea]) w (tl.V_verts_src hwV) hwout
    rw [tl.V_verts_zero_false hwV, hwhot] at hcut
    contradiction
  · have heB : tl.HasB e.1 := by
      by_contra hnoB
      exact hnotP ⟨⟨a, by
        cases hs : tl.side a
        · rfl
        · exact (hwP.2 ⟨a, hs, hwhot⟩).elim, hea⟩, hnoB⟩
    obtain ⟨b, hsb, heb⟩ := heB
    have hwb : w (pt b.val) = true := by
      apply compare_outside (D := D) (y := pt a.val) (z := pt b.val) _ tl.L tl.hr.1 _
        w (tl.V_verts_src hwV) hwout hwhot
      · intro f htr ho hf
        rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
        · exact hf
        · exact (ho ((of_decide_eq_true hf) ▸ sd.1)).elim
      · intro d hd ho
        by_cases hde : d = e
        · exact Or.inl (fun _ => hde ▸ heb)
        · right
          intro v hv rd _
          exact (hde (hbar d hd ho v hv rd)).elim
    exact hwP.2 ⟨b, hsb, hwb⟩

theorem even_card_of_fpf_involution {α : Type} [DecidableEq α] (S : Finset α)
    (ι : α → α) (hmem : ∀ x ∈ S, ι x ∈ S) (hinv : ∀ x ∈ S, ι (ι x) = x)
    (hfpf : ∀ x ∈ S, ι x ≠ x) : S.card % 2 = 0 := by
  have go (n : ℕ) (S : Finset α) (hn : S.card = n)
      (hmem : ∀ x ∈ S, ι x ∈ S) (hinv : ∀ x ∈ S, ι (ι x) = x)
      (hfpf : ∀ x ∈ S, ι x ≠ x) : S.card % 2 = 0 := by
    induction n using Nat.strong_induction_on generalizing S with
    | ind n ih =>
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · let S' := (S.erase x).erase (ι x)
        have hix : ι x ∈ S := hmem x hx
        have hne : ι x ≠ x := hfpf x hx
        have hix' : ι x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne, hix⟩
        have hcard : S'.card + 2 = S.card := by
          have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hix'
          have h2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
          omega
        have hS'mem : ∀ y ∈ S', ι y ∈ S' := by
          intro y hy
          obtain ⟨hy1, hy2⟩ := Finset.mem_erase.mp hy
          obtain ⟨hy3, hyS⟩ := Finset.mem_erase.mp hy2
          refine Finset.mem_erase.mpr ⟨fun eq => hy3 (by rw [← hinv y hyS, eq, hinv x hx]),
            Finset.mem_erase.mpr ⟨fun eq => hy1 (by rw [← hinv y hyS, eq]), hmem y hyS⟩⟩
        have hsub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        have hih := ih S'.card (by omega) S' rfl hS'mem (fun y hy => hinv y (hsub hy))
          (fun y hy => hfpf y (hsub hy))
        omega
  exact go S.card S rfl hmem hinv hfpf

theorem case1_cold_and_exit_impossible (tl : TightLone)
    (hdeg1 : ∀ w : Fn, tl.PureA w → ∀ d1 ∈ tl.L, ∀ d2 ∈ tl.L, Reads d1 w → Reads d2 w → d1 = d2)
    {a b1 b2 : Fin tl.N} (hsa : tl.side a = false)
    (hab1 : tl.K.Adj a b1) (hab2 : tl.K.Adj a b2) (hbne : b1 ≠ b2)
    {D : Finset Fn} {p : Fn} {e : Ent}
    (sd : Side a.val D) (hpure : ∀ x ∈ D, tl.PureA x) (hpD : p ∈ D)
    (heL : e ∈ tl.L) (heout : e.1 ∉ D) (hrep : Reads e p)
    (hop : e.2.2.2 = true) (hbar : Barrier tl.L D e) : False := by
  classical
  have hsb1 : tl.side b1 = true := by
    have := tl.hbip a b1 hab1; rw [hsa] at this; cases h : tl.side b1 <;> simp_all
  have hsb2 : tl.side b2 = true := by
    have := tl.hbip a b2 hab2; rw [hsa] at this; cases h : tl.side b2 <;> simp_all
  have hne_ops : e.2.1 ≠ e.2.2.1 := red_operands_ne tl.hr e heL
  obtain ⟨q, hreq, hne_pq⟩ : ∃ q, Reads e q ∧ p ≠ q := by
    rcases hrep with h | h
    · exact ⟨e.2.2.1, Or.inr rfl, h ▸ hne_ops⟩
    · exact ⟨e.2.1, Or.inl rfl, (h ▸ hne_ops).symm⟩
  have he_eq : e.1 = fun y => p y && q y := and_operands tl.hr.1 heL hop hrep hreq hne_pq
  have he_noB : ¬ tl.HasB e.1 := by
    rintro ⟨b, hsb, hb⟩
    rw [he_eq] at hb
    simp only [Bool.and_eq_true] at hb
    exact (hpure p hpD).2 ⟨b, hsb, hb.1⟩
  have he_noA : ¬ tl.HasA e.1 := fun hA => (tl.no_pure_and_gate heL hop).1 ⟨hA, he_noB⟩
  have he_cold : ∀ x : Fin tl.N, e.1 (pt x.val) = false := by
    intro x
    cases h : e.1 (pt x.val)
    · rfl
    · cases hsx : tl.side x
      · exact (he_noA ⟨x, hsx, h⟩).elim
      · exact (he_noB ⟨x, hsx, h⟩).elim
  have he_notQ : e.1 ∉ tl.Q := fun hQ => he_noA (tl.q_both hQ).1
  have he_notT : e.1 ∉ tl.T := by
    intro hT
    have hboth := (tl.term_operands_both hT heL rfl)
    rcases hrep with h | h
    · exact (hpure p hpD).2 (h ▸ hboth.1).2
    · exact (hpure p hpD).2 (h ▸ hboth.2).2
  have hp_only_e : ∀ d ∈ tl.L, Reads d p → d = e :=
    fun d hd rd => hdeg1 p (hpure p hpD) d hd e heL rd hrep
  have he_zero : e.1 (fun _ => false) = false :=
    tl.V_verts_zero_false (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, heL, rfl⟩)))
  have hout_cold_a : ∀ w ∈ tl.V_verts, w ∉ D → w (pt a.val) = false := by
    intro w hwV hwout
    have away : Away a.val (fun _ => false) (pt a.val) := fun i hi => by simp [pt, hi]
    have hcut := cut_agree tl.hr.1 sd.1 away (fun d hd ho v hv rd => by
      rw [hbar d hd ho v hv rd, he_zero, he_cold a]) w (tl.V_verts_src hwV) hwout
    rw [tl.V_verts_zero_false hwV] at hcut
    exact hcut.symm
  have hq_notD : q ∉ D := by
    intro hqD
    have h1 := sd.2 p hpD
    have h2 := sd.2 q hqD
    have h3 := he_cold a
    simp only [he_eq, h1, h2] at h3
    simp at h3
  have hqV : q ∈ tl.V_verts := (tl.A_edges_endpoints (tl.A_edges_mem.mpr ⟨e, heL, hreq, rfl⟩)).1
  have hpV : p ∈ tl.V_verts := (tl.A_edges_endpoints (tl.A_edges_mem.mpr ⟨e, heL, hrep, rfl⟩)).1
  have hq_on_b : ∀ b : Fin tl.N, tl.K.Adj a b → q (pt b.val) = true := by
    intro b hab
    obtain ⟨t, ht, hton⟩ := bip_bundle_term tl.hb tl.hptf (tl.hbip a b hab) hab
    have he_on : e.1 (pr a.val b.val) = true := by
      cases h : e.1 (pr a.val b.val)
      · exfalso
        have htout : t ∉ D := fun h' =>
          Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht a).symm.trans (sd.2 _ h'))
        have hcut := cut_agree tl.hr.1 sd.1 (pair_away a.val b.val) (fun d hd ho v hv rd => by
          rw [hbar d hd ho v hv rd, he_cold b, h]) t (tl.hb.2.1 t ht) htout
        rw [bip_term_off tl.hb tl.hptf ht b, hton] at hcut
        contradiction
      · rfl
    rw [he_eq] at he_on
    have hqab : q (pr a.val b.val) = true := (Bool.and_eq_true _ _ |>.mp he_on).2
    have hq_same : q (pt b.val) = q (pr a.val b.val) := by
      apply cut_agree (cone_valid tl.hr.1 q) sd.1 (pair_away a.val b.val) _ q
        (term_source (tl.V_verts_src hqV)) hq_notD
      intro d hd ho v hv rd
      have hde := hbar d (cone_mem.mp hd).1 ho v hv rd
      exfalso
      have hr1 := reach_rank tl.hr (hde ▸ (cone_mem.mp hd).2)
      have hr2 := link_rank tl.hr (show Link tl.L q e.1 from ⟨e, heL, hreq, rfl⟩)
      omega
    exact hq_same.trans hqab
  have hqb1 : q (pt b1.val) = true := hq_on_b b1 hab1
  have hqb2 : q (pt b2.val) = true := hq_on_b b2 hab2
  have hp_only_a : ∀ a' : Fin tl.N, tl.side a' = false → p (pt a'.val) = true → a' = a := by
    intro a' hsa' hpa'
    by_contra hne'
    have hmp := src_mono tl.hr.1 (tl.V_verts_src hpV)
    have hmq := src_mono tl.hr.1 (tl.V_verts_src hqV)
    have hcross (b : Fin tl.N) (hab : tl.K.Adj a b) (hqb : q (pt b.val) = true) : tl.K.Adj a' b := by
      obtain ⟨t, ht, hton⟩ := bip_bundle_term tl.hb tl.hptf (tl.hbip a b hab) hab
      have htout : t ∉ D := fun h' =>
        Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht a).symm.trans (sd.2 _ h'))
      have he_ab : e.1 (pr a'.val b.val) = true := by
        rw [he_eq]; simp [pair_mono_left hmp a'.val b.val hpa', pair_mono_right hmq a'.val b.val hqb]
      have hton' : t (pr a'.val b.val) = true := by
        apply compare_outside (D := D) (y := pr a.val b.val) (z := pr a'.val b.val) _ tl.L tl.hr.1 _
          t (tl.hb.2.1 t ht) htout hton
        · intro f htr ho hf
          rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
          · exact hf
          · rcases of_decide_eq_true hf with ha' | hb'
            · exact (ho (ha' ▸ sd.1)).elim
            · exact decide_eq_true (Or.inr hb')
        · intro d hd ho
          by_cases hde : d = e
          · exact Or.inl (fun _ => hde ▸ he_ab)
          · right; intro v hv rd _; exact (hde (hbar d hd ho v hv rd)).elim
      have hne_sb : tl.side a' ≠ tl.side b := by
        have := tl.hbip a b hab; rw [hsa] at this; rw [hsa']; exact this
      exact bip_term_edge tl.hb tl.hptf ht hne_sb hton'
    exact noRing4 tl.hf hab1 hbne.symm (hcross b1 hab1 hqb1).symm (Ne.symm hne')
      (hcross b2 hab2 hqb2) hbne hab2.symm hne'
  have hp_cold_ne : ∀ x : Fin tl.N, x ≠ a → p (pt x.val) = false := by
    intro x hxa
    cases h : p (pt x.val)
    · rfl
    · cases hsx : tl.side x
      · exact (hxa (hp_only_a x hsx h)).elim
      · exact ((hpure p hpD).2 ⟨x, hsx, h⟩).elim
  let Le : List Ent := tl.L.filter fun d => decide (d ≠ e)
  have hLe_sub : ∀ d ∈ Le, d ∈ tl.L := fun d hd => (List.mem_filter.mp hd).1
  have hLe_ne : ∀ d ∈ Le, d ≠ e := fun d hd => of_decide_eq_true (List.mem_filter.mp hd).2
  have hreach_below_e : ∀ u v : Fn, Reaches tl.L u v → rank tl.L v < rank tl.L e.1 → Reaches Le u v := by
    intro u v h hr
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y hux step ih =>
      obtain ⟨d, hd, rd, rfl⟩ := step
      have hde : d ≠ e := fun eq => by rw [eq] at hr; omega
      have hrx : rank tl.L x < rank tl.L e.1 := (link_rank tl.hr ⟨d, hd, rd, rfl⟩).trans hr
      exact (ih hrx).tail ⟨d, List.mem_filter.mpr ⟨hd, decide_eq_true hde⟩, rd, rfl⟩
  have hreach_above_e : ∀ u v : Fn, Reaches tl.L u v → rank tl.L e.1 ≤ rank tl.L u → Reaches Le u v := by
    intro u v h hr
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y hux step ih =>
      obtain ⟨d, hd, rd, rfl⟩ := step
      have hrx : rank tl.L e.1 ≤ rank tl.L x := hr.trans (reach_rank tl.hr hux)
      have hlt := link_rank tl.hr (show Link tl.L x d.1 from ⟨d, hd, rd, rfl⟩)
      have hde : d ≠ e := fun eq => by rw [eq] at hlt; omega
      exact ih.tail ⟨d, List.mem_filter.mpr ⟨hd, decide_eq_true hde⟩, rd, rfl⟩
  have path_exit : ∀ {K0 : List Ent} {S0 : Finset Fn} {x y : Fn},
      Reaches K0 x y → x ∈ S0 → y ∉ S0 →
      ∃ d ∈ K0, d.1 ∉ S0 ∧ (∃ v ∈ S0, Reads d v) ∧ Reaches K0 d.1 y := by
    intro K0 S0 x y hp
    induction hp with
    | refl => intro hx hy; exact (hy hx).elim
    | @tail u w hxu step ih =>
      intro hx hw
      by_cases huS : u ∈ S0
      · obtain ⟨d, hd, rd, rfl⟩ := step
        exact ⟨d, hd, hw, ⟨u, huS, rd⟩, Relation.ReflTransGen.refl⟩
      · obtain ⟨d, hd, ho, hv, hdu⟩ := ih hx huS
        exact ⟨d, hd, ho, hv, hdu.tail step⟩
  have hstep3 : ∃ z1 t1, Reaches Le z1 q ∧ Reaches Le z1 t1 ∧ Reaches Le e.1 t1 := by
    obtain ⟨t1, ht1, ht1_on⟩ := bip_bundle_term tl.hb tl.hptf (tl.hbip a b1 hab1) hab1
    have ht1_out : t1 ∉ D := fun h' =>
      Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht1 a).symm.trans (sd.2 _ h'))
    have he_in_t1 : e ∈ cone tl.L t1 := by
      by_contra hno
      have hcut := cut_agree (cone_valid tl.hr.1 t1) sd.1 (pair_away a.val b1.val) (by
        intro d hd ho v hv rd
        have hde := hbar d (cone_mem.mp hd).1 ho v hv rd
        exact (hno (hde ▸ hd)).elim) t1 (term_source (tl.hb.2.1 t1 ht1)) ht1_out
      rw [bip_term_off tl.hb tl.hptf ht1 b1, ht1_on] at hcut
      contradiction
    have he_t1 : Reaches Le e.1 t1 := hreach_above_e e.1 t1 (cone_mem.mp he_in_t1).2 le_rfl
    have he_ne_t1 : e.1 ≠ t1 := fun eq => he_notT (eq ▸ ht1)
    have hwalk := cone_walk (cone_valid tl.hb.1 t1) (term_source (tl.hb.2.1 t1 ht1))
      (bip_term_off tl.hb tl.hptf ht1 b1) (bip_term_off tl.hb tl.hptf ht1 a) (pair_comm _ _ ▸ ht1_on)
    rcases hwalk with ⟨z1, hfork1⟩ | ⟨hs, hstop1⟩
    · obtain ⟨Dz1, sdz1, hz1_in, fz1, _⟩ := hfork1
      have hre_z1_q : Reaches Le z1 q := by
        by_cases hq1 : q ∈ Dz1
        · have he_out1 : e.1 ∉ Dz1 := fun h =>
            Bool.false_ne_true ((he_cold b1).symm.trans (sdz1.2 _ h))
          have heq := fz1 e he_in_t1 he_out1 q hq1 hreq
          rw [heq]
        · have hpathq : Reaches (cone tl.L q) (Proj b1.val) q :=
            reaches_of_hot_in_cone tl.hr.1 (term_source (tl.V_verts_src hqV))
              (tl.V_verts_ne_const hqV true) hqb1
          obtain ⟨d, hdq, hdo, ⟨v, hvD, rdv⟩, hd_to_q⟩ := path_exit hpathq sdz1.1 hq1
          have hq_to_t1 : Reaches tl.L q t1 :=
            (Relation.ReflTransGen.single ⟨e, heL, hreq, rfl⟩).trans (cone_mem.mp he_in_t1).2
          have hdK : d ∈ cone tl.L t1 :=
            cone_mem.mpr ⟨(cone_mem.mp hdq).1, (cone_mem.mp hdq).2.trans hq_to_t1⟩
          have hvz := fz1 d hdK hdo v hvD rdv
          have hrq : rank tl.L q < rank tl.L e.1 := link_rank tl.hr ⟨e, heL, hreq, rfl⟩
          have hreachL : Reaches tl.L z1 q :=
            (Relation.ReflTransGen.single ⟨d, (cone_mem.mp hdq).1, hvz ▸ rdv, rfl⟩).trans
              (reaches_mono (fun x hx => (cone_mem.mp hx).1) hd_to_q)
          exact hreach_below_e z1 q hreachL hrq
      have hre_z1_t1 : Reaches Le z1 t1 := by
        by_contra hno
        let K1 := cone tl.L t1
        let Rz := (K1.map Prod.fst).toFinset.filter fun w => Reaches Le z1 w
        let Dbig : Finset Fn := D ∪ Dz1 ∪ Rz ∪ {e.1}
        have ht1_outB : t1 ∉ Dbig := by
          simp only [Dbig, Finset.mem_union, Finset.mem_singleton, not_or]
          refine ⟨⟨⟨ht1_out, fun h =>
            Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht1 b1).symm.trans (sdz1.2 _ h))⟩,
            fun h => hno (Finset.mem_filter.mp h).2⟩, he_ne_t1.symm⟩
        have hfrontB : Frontier K1 Dbig e.1 := by
          intro d hd ho v hv rd
          have hd_ne_e : d ≠ e := fun eq => ho (by simp [Dbig, eq])
          have hdLe : d ∈ Le := List.mem_filter.mpr ⟨(cone_mem.mp hd).1, decide_eq_true hd_ne_e⟩
          simp only [Dbig, Finset.mem_union, Finset.mem_singleton] at hv
          rcases hv with ((hvD | hvz1) | hvr) | rfl
          · exact (hd_ne_e (hbar d (cone_mem.mp hd).1 (fun h => ho (by simp [Dbig, h])) v hvD rd)).elim
          · have hv_eq := fz1 d hd (fun h => ho (by simp [Dbig, h])) v hvz1 rd
            exfalso; apply ho
            have hmem : d.1 ∈ Rz := Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩),
               Relation.ReflTransGen.single ⟨d, hdLe, hv_eq ▸ rd, rfl⟩⟩
            simp [Dbig, hmem]
          · exfalso; apply ho
            have hrz : Reaches Le z1 v := (Finset.mem_filter.mp hvr).2
            have hmem : d.1 ∈ Rz := Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩),
               hrz.tail ⟨d, hdLe, rd, rfl⟩⟩
            simp [Dbig, hmem]
          · rfl
        exact tl.gate_cannot_dominate_pair heL he_notQ ht1 ht1_on he_ne_t1
          (by simp [Dbig, sd.1]) (by simp [Dbig, sdz1.1]) ht1_outB (by simp [Dbig]) hfrontB
      exact ⟨z1, t1, hre_z1_q, hre_z1_t1, he_t1⟩
    · exfalso
      obtain ⟨Ds, sds, _, bars, hhsK, _, offB, _⟩ := hstop1
      have hq_inS : q ∈ Ds := by
        by_contra hqo
        have hqs : Src (cone tl.L t1) q := source_operand (cone_valid tl.hb.1 t1) he_in_t1 hreq
        have awayB : Away b1.val (fun _ => false) (pt b1.val) := fun i hi => by simp [pt, hi]
        have hcut := cut_agree (cone_valid tl.hb.1 t1) sds.1 awayB (fun d hd ho v hv rd => by
          rw [bars d hd ho v hv rd]
          have hhz : hs.1 (fun _ => false) = false := by
            cases hh : hs.1 (fun _ => false)
            · rfl
            · have := mono_ent (cone_valid tl.hb.1 t1) hhsK _ (pt b1.val) (by simp) hh
              simp [offB] at this
          rw [hhz, offB]) q hqs hqo
        rw [tl.V_verts_zero_false hqV, hqb1] at hcut
        contradiction
      have he_outS : e.1 ∉ Ds := fun h => Bool.false_ne_true ((he_cold b1).symm.trans (sds.2 _ h))
      have he_eq_hs : e = hs := bars e he_in_t1 he_outS q hq_inS hreq
      have hbel : Below e.1 t1 := by
        intro y hey
        have ht1_outU : t1 ∉ D ∪ Ds := by
          intro h; rcases Finset.mem_union.mp h with h | h
          · exact ht1_out h
          · exact Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht1 b1).symm.trans (sds.2 _ h))
        apply compare_outside (D := D ∪ Ds) (y := pr a.val b1.val) (z := y) _ (cone tl.L t1)
          (cone_valid tl.hb.1 t1) _ t1 (term_source (tl.hb.2.1 t1 ht1)) ht1_outU ht1_on
        · intro f htr ho hf
          rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
          · exact hf
          · rcases of_decide_eq_true hf with ha' | hb'
            · exact (ho (Finset.mem_union_left _ (ha' ▸ sd.1))).elim
            · exact (ho (Finset.mem_union_right _ (hb' ▸ sds.1))).elim
        · intro d hd ho
          by_cases hde : d = e
          · exact Or.inl (fun _ => hde ▸ hey)
          · right; intro v hv rd _
            rcases Finset.mem_union.mp hv with hvD | hvS
            · exact (hde (hbar d (cone_mem.mp hd).1 (fun h => ho (Finset.mem_union_left _ h)) v hvD rd)).elim
            · exact (hde ((bars d hd (fun h => ho (Finset.mem_union_right _ h)) v hvS rd).trans he_eq_hs.symm)).elim
      have hsink : ∀ v, ¬ Link tl.L e.1 v :=
        fun _ => safe_sink tl.hb (le_of_eq tl.hLT_eq) tl.hbest (fun y hy => (tl.hb.2.2 y).2 ⟨t1, ht1, hbel y hy⟩)
      exact he_ne_t1 (sink_reach hsink (cone_mem.mp he_in_t1).2)
  let ReconvLe (y : Fn) : Prop :=
    ∃ hy : y ∈ tl.Q, tl.c1 hy ≠ e ∧ tl.c2 hy ≠ e ∧
      ∃ x, Reaches Le (tl.c1 hy).1 x ∧ Reaches Le (tl.c2 hy).1 x
  let Qbad : Finset Fn := tl.Q.filter fun y => ¬ ReconvLe y
  have hQbad_props : ∀ y ∈ Qbad, ∃ hy : y ∈ tl.Q, ∃ ty ∈ tl.T,
      Reaches Le y p ∧ Reaches Le y q ∧ Reaches Le y ty ∧ Reaches Le e.1 ty := by
    intro y hyb
    obtain ⟨hyQ, hnoR⟩ := Finset.mem_filter.mp hyb
    obtain ⟨ty, hty, ony, forky⟩ := tl.eA_charge hyQ
    have hnot_dead : e.1 (pr (tl.eA hyQ).1.val (tl.eA hyQ).2.val) = true := by
      cases h : e.1 (pr (tl.eA hyQ).1.val (tl.eA hyQ).2.val)
      · exfalso
        exact hnoR ⟨hyQ, tl.dead_gate_still_reconv_A hyQ hty ony forky heL h⟩
      · rfl
    have he_in_ty : e ∈ cone tl.L ty := by
      by_contra hno
      have hc := tl.cone_readers_of_Q hyQ forky
      have hc1ne : tl.c1 hyQ ≠ e := fun eq => hno (eq ▸ hc.1)
      have hc2ne : tl.c2 hyQ ≠ e := fun eq => hno (eq ▸ hc.2.1)
      have h1 : Reaches Le (tl.c1 hyQ).1 ty := by
        have hp : Reaches (cone tl.L ty) (tl.c1 hyQ).1 ty :=
          reaches_in_cone (cone_mem.mp hc.1).2 Relation.ReflTransGen.refl
        exact reaches_mono (fun d hd => List.mem_filter.mpr ⟨(cone_mem.mp hd).1,
          decide_eq_true (show d ≠ e from fun eq => hno (eq ▸ hd))⟩) hp
      have h2 : Reaches Le (tl.c2 hyQ).1 ty := by
        have hp : Reaches (cone tl.L ty) (tl.c2 hyQ).1 ty :=
          reaches_in_cone (cone_mem.mp hc.2.1).2 Relation.ReflTransGen.refl
        exact reaches_mono (fun d hd => List.mem_filter.mpr ⟨(cone_mem.mp hd).1,
          decide_eq_true (show d ≠ e from fun eq => hno (eq ▸ hd))⟩) hp
      exact hnoR ⟨hyQ, hc1ne, hc2ne, ty, h1, h2⟩
    have he_to_ty : Reaches Le e.1 ty := hreach_above_e e.1 ty (cone_mem.mp he_in_ty).2 le_rfl
    have he_ne_ty : e.1 ≠ ty := fun eq => he_notT (eq ▸ hty)
    rw [he_eq] at hnot_dead
    obtain ⟨hpon, hqon⟩ := Bool.and_eq_true _ _ |>.mp hnot_dead
    have hay_ne_a : (tl.eA hyQ).1 ≠ a := by
      intro eq
      have hyV : y ∈ tl.V_verts :=
        (tl.A_edges_endpoints (tl.A_edges_mem.mpr ⟨tl.c1 hyQ, (tl.c1_c2_reconv hyQ).1, (tl.c1_c2_reconv hyQ).2.2.2.1, rfl⟩)).1
      have hyout : y ∉ D := fun hyD => (hpure y hyD).2 (tl.q_both hyQ).2
      have := hout_cold_a y hyV hyout
      rw [← eq, fork_hot forky] at this
      exact Bool.false_ne_true this.symm
    have hby_ne_a : (tl.eA hyQ).2 ≠ a := by
      intro eq; have hok := tl.hMok _ (tl.eA_mem hyQ); rw [eq, hsa] at hok; exact Bool.false_ne_true hok.2.1
    have hpa : p (pt (tl.eA hyQ).1.val) = false := hp_cold_ne _ hay_ne_a
    have hpb : p (pt (tl.eA hyQ).2.val) = false := hp_cold_ne _ hby_ne_a
    have hpy_src : Src (cone tl.L ty) p := source_operand (cone_valid tl.hb.1 ty) he_in_ty hrep
    have hpa_reach : Reaches (cone tl.L ty) (Proj (tl.eA hyQ).1.val) p :=
      reaches_input (cone_valid tl.hb.1 ty) hpy_src (pair_away _ _) (by rw [hpb, hpon]; decide)
    have hpb_reach : Reaches (cone tl.L ty) (Proj (tl.eA hyQ).2.val) p :=
      reaches_input (cone_valid tl.hb.1 ty) hpy_src (pair_away _ _) (by rw [hpa, pair_comm, hpon]; decide)
    obtain ⟨Dy, sdy, hy_in, fy, _⟩ := forky
    have hp_out_Dy : p ∉ Dy := fun hpDy => Bool.false_ne_true (hpa.symm.trans (sdy.2 p hpDy))
    obtain ⟨dp, hdpK, hdpo, ⟨vp, hvpD, rdvp⟩, hdp_p⟩ := path_exit hpa_reach sdy.1 hp_out_Dy
    have hvpy := fy dp hdpK hdpo vp hvpD rdvp
    have hy_to_p : Reaches Le y p :=
      hreach_below_e y p ((Relation.ReflTransGen.single ⟨dp, (cone_mem.mp hdpK).1, hvpy ▸ rdvp, rfl⟩).trans
        (reaches_mono (fun x hx => (cone_mem.mp hx).1) hdp_p)) (link_rank tl.hr ⟨e, heL, hrep, rfl⟩)
    obtain ⟨hy_stop, hstop_y, _⟩ := tl.eA_stop hyQ hty ony
    obtain ⟨Ds, sds, _, bars, hhsK, _, offB, offAy, u0, v0, ru0, rv0, _, hv0a, _⟩ := hstop_y
    have hp_out_Ds : p ∉ Ds := fun hpDs => Bool.false_ne_true (hpb.symm.trans (sds.2 p hpDs))
    obtain ⟨ds_g, hdsK, hdso, ⟨vs, hvsD, rdvs⟩, hds_p⟩ := path_exit hpb_reach sds.1 hp_out_Ds
    have hds_eq : ds_g = hy_stop := bars ds_g hdsK hdso vs hvsD rdvs
    have hy_to_q : Reaches Le y q := by
      have hqy_src : Src (cone tl.L ty) q := source_operand (cone_valid tl.hb.1 ty) he_in_ty hreq
      by_cases hqa : q (pt (tl.eA hyQ).1.val) = true
      · by_cases hqDy : q ∈ Dy
        · have he_out_Dy : e.1 ∉ Dy := fun h =>
            Bool.false_ne_true ((he_cold (tl.eA hyQ).1).symm.trans (sdy.2 _ h))
          have hqy := fy e he_in_ty he_out_Dy q hqDy hreq
          rw [hqy]
        · have hqa_reach : Reaches (cone tl.L ty) (Proj (tl.eA hyQ).1.val) q :=
            reaches_of_hot_in_cone tl.hr.1 hqy_src (tl.V_verts_ne_const hqV true) hqa
          obtain ⟨dq, hdqK, hdqo, ⟨vq, hvqD, rdvq⟩, hdq_q⟩ := path_exit hqa_reach sdy.1 hqDy
          have hvqy := fy dq hdqK hdqo vq hvqD rdvq
          exact hreach_below_e y q
            ((Relation.ReflTransGen.single ⟨dq, (cone_mem.mp hdqK).1, hvqy ▸ rdvq, rfl⟩).trans
              (reaches_mono (fun x hx => (cone_mem.mp hx).1) hdq_q))
            (link_rank tl.hr ⟨e, heL, hreq, rfl⟩)
      · by_cases hqb : q (pt (tl.eA hyQ).2.val) = true
        · exfalso
          have hq_in_Ds : q ∈ Ds := by
            by_contra hqo
            have awayB : Away (tl.eA hyQ).2.val (fun _ => false) (pt (tl.eA hyQ).2.val) :=
              fun i hi => by simp [pt, hi]
            have hcut := cut_agree (cone_valid tl.hb.1 ty) sds.1 awayB (fun d hd ho v hv rd => by
              rw [bars d hd ho v hv rd]
              have hhz : hy_stop.1 (fun _ => false) = false := by
                cases hh : hy_stop.1 (fun _ => false)
                · rfl
                · have := mono_ent (cone_valid tl.hb.1 ty) hhsK _ (pt (tl.eA hyQ).2.val) (by simp) hh
                  simp [offB] at this
              rw [hhz, offB]) q hqy_src hqo
            rw [tl.V_verts_zero_false hqV, hqb] at hcut
            contradiction
          have he_out_Ds : e.1 ∉ Ds := fun h =>
            Bool.false_ne_true ((he_cold (tl.eA hyQ).2).symm.trans (sds.2 _ h))
          have he_eq_h := bars e he_in_ty he_out_Ds q hq_in_Ds hreq
          have hr1 := reach_rank tl.hr (hds_eq ▸ reaches_mono (fun x hx => (cone_mem.mp hx).1) hds_p)
          have hr2 := link_rank tl.hr (show Link tl.L p e.1 from ⟨e, heL, hrep, rfl⟩)
          rw [← he_eq_h] at hr1
          omega
        ·
          have hqa_f : q (pt (tl.eA hyQ).1.val) = false := by
            cases h : q (pt (tl.eA hyQ).1.val)
            · rfl
            · exact (hqa h).elim
          have hqb_f : q (pt (tl.eA hyQ).2.val) = false := by
            cases h : q (pt (tl.eA hyQ).2.val)
            · rfl
            · exact (hqb h).elim
          have hqa_reach : Reaches (cone tl.L ty) (Proj (tl.eA hyQ).1.val) q :=
            reaches_input (cone_valid tl.hb.1 ty) hqy_src (pair_away _ _) (by rw [hqb_f, hqon]; decide)
          have hq_out_Dy : q ∉ Dy := fun hqDy => Bool.false_ne_true (hqa_f.symm.trans (sdy.2 q hqDy))
          obtain ⟨dq, hdqK, hdqo, ⟨vq, hvqD, rdvq⟩, hdq_q⟩ := path_exit hqa_reach sdy.1 hq_out_Dy
          have hvqy := fy dq hdqK hdqo vq hvqD rdvq
          exact hreach_below_e y q
            ((Relation.ReflTransGen.single ⟨dq, (cone_mem.mp hdqK).1, hvqy ▸ rdvq, rfl⟩).trans
              (reaches_mono (fun x hx => (cone_mem.mp hx).1) hdq_q))
            (link_rank tl.hr ⟨e, heL, hreq, rfl⟩)
    have hy_to_ty : Reaches Le y ty := by
      by_contra hno_ty
      let Ky := cone tl.L ty
      let Ry := (Ky.map Prod.fst).toFinset.filter fun w => Reaches Le y w
      have hy_to_hs : Reaches Le y hy_stop.1 := by
        have hv0_src : Src Ky v0 := source_operand (cone_valid tl.hb.1 ty) hhsK rv0
        have hv0_ne1 : v0 ≠ fun _ => true := by
          rcases rv0 with rfl | rfl
          · exact (red_no_const tl.hr hy_stop (cone_mem.mp hhsK).1 true).1
          · exact (red_no_const tl.hr hy_stop (cone_mem.mp hhsK).1 true).2
        have hv0_reach : Reaches Ky (Proj (tl.eA hyQ).1.val) v0 :=
          reaches_of_hot_in_cone tl.hr.1 hv0_src hv0_ne1 hv0a
        have hhs_out : hy_stop.1 ∉ Dy := fun h => Bool.false_ne_true (offAy.symm.trans (sdy.2 _ h))
        have hpath_hs : Reaches Ky (Proj (tl.eA hyQ).1.val) hy_stop.1 :=
          hv0_reach.tail ⟨hy_stop, hhsK, rv0, rfl⟩
        obtain ⟨d0, hd0K, hd0o, ⟨v1, hv1D, rdv1⟩, hd0_hs⟩ := path_exit hpath_hs sdy.1 hhs_out
        have hv1y := fy d0 hd0K hd0o v1 hv1D rdv1
        have hhs_le_p : rank tl.L hy_stop.1 ≤ rank tl.L p :=
          reach_rank tl.hr (hds_eq ▸ reaches_mono (fun x hx => (cone_mem.mp hx).1) hds_p)
        have hlt_e : rank tl.L hy_stop.1 < rank tl.L e.1 :=
          lt_of_le_of_lt hhs_le_p (link_rank tl.hr ⟨e, heL, hrep, rfl⟩)
        exact hreach_below_e y hy_stop.1
          ((Relation.ReflTransGen.single ⟨d0, (cone_mem.mp hd0K).1, hv1y ▸ rdv1, rfl⟩).trans
            (reaches_mono (fun x hx => (cone_mem.mp hx).1) hd0_hs)) hlt_e
      let Dbig : Finset Fn := Dy ∪ Ds ∪ Ry ∪ {e.1}
      have hty_outB : ty ∉ Dbig := by
        simp only [Dbig, Finset.mem_union, Finset.mem_singleton, not_or]
        refine ⟨⟨⟨fun h => Bool.false_ne_true ((bip_term_off tl.hb tl.hptf hty (tl.eA hyQ).1).symm.trans (sdy.2 _ h)),
          fun h => Bool.false_ne_true ((bip_term_off tl.hb tl.hptf hty (tl.eA hyQ).2).symm.trans (sds.2 _ h))⟩,
          fun h => hno_ty (Finset.mem_filter.mp h).2⟩, he_ne_ty.symm⟩
      have hfrontB : Frontier Ky Dbig e.1 := by
        intro d hd ho v hv rd
        have hd_ne_e : d ≠ e := fun eq => ho (by simp [Dbig, eq])
        have hdLe : d ∈ Le := List.mem_filter.mpr ⟨(cone_mem.mp hd).1, decide_eq_true hd_ne_e⟩
        simp only [Dbig, Finset.mem_union, Finset.mem_singleton] at hv
        rcases hv with ((hvDy | hvDs) | hvr) | rfl
        · have hvy := fy d hd (fun h => ho (by simp [Dbig, h])) v hvDy rd
          exfalso; apply ho
          have hmem : d.1 ∈ Ry := Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩),
             Relation.ReflTransGen.single ⟨d, hdLe, hvy ▸ rd, rfl⟩⟩
          simp [Dbig, hmem]
        · have hd_hs := bars d hd (fun h => ho (by simp [Dbig, h])) v hvDs rd
          exfalso; apply ho
          have hmem : d.1 ∈ Ry := Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩), hd_hs ▸ hy_to_hs⟩
          simp [Dbig, hmem]
        · exfalso; apply ho
          have hry : Reaches Le y v := (Finset.mem_filter.mp hvr).2
          have hmem : d.1 ∈ Ry := Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩), hry.tail ⟨d, hdLe, rd, rfl⟩⟩
          simp [Dbig, hmem]
        · rfl
      exact tl.gate_cannot_dominate_pair heL he_notQ hty ony he_ne_ty
        (by simp [Dbig, sdy.1]) (by simp [Dbig, sds.1]) hty_outB (by simp [Dbig]) hfrontB
    exact ⟨hyQ, ty, hty, hy_to_p, hy_to_q, hy_to_ty, he_to_ty⟩
  have he_in_pair_bad : ∀ (y : Fn) (hy : y ∈ tl.Q), tl.c1 hy = e ∨ tl.c2 hy = e → y ∈ Qbad := by
    intro y hy hor
    refine Finset.mem_filter.mpr ⟨hy, ?_⟩
    rintro ⟨_, h1, h2, _⟩
    exact hor.elim h1 h2
  have he_ops_pq : ∀ u, Reads e u → u = p ∨ u = q := by
    intro u rdu
    rcases hrep with hp1 | hp2 <;> rcases hreq with hq1 | hq2
    · exact (hne_pq (hp1.symm.trans hq1)).elim
    · rcases rdu with rfl | rfl; exact Or.inl hp1; exact Or.inr hq2
    · rcases rdu with rfl | rfl; exact Or.inr hq1; exact Or.inl hp2
    · exact (hne_pq (hp2.symm.trans hq2)).elim
  have hLe_out_ne : ∀ u v, Link Le u v → v ≠ e.1 := by
    intro u v ⟨d, hd, _, hdv⟩ heq
    exact hLe_ne d hd (output_unique tl.hr (hLe_sub d hd) heL (hdv.trans heq))
  rcases Qbad.eq_empty_or_nonempty with hQempty | hQne
  ·
    have hqe_notD : (q, e.1) ∉ tl.D_drop := by
      intro hm
      obtain ⟨y, hy, heq⟩ := tl.D_drop_mem.mp hm
      obtain ⟨hyq, hce⟩ := Prod.mk.inj heq
      have hc1e : tl.c1 hy = e := output_unique tl.hr (tl.c1_c2_reconv hy).1 heL hce.symm
      have hyb := he_in_pair_bad y hy (Or.inl hc1e)
      rw [hQempty] at hyb
      exact Finset.notMem_empty _ hyb
    let Dstar : Finset (Fn × Fn) := insert (q, e.1) tl.D_drop
    have hDsub : Dstar ⊆ tl.A_edges :=
      Finset.insert_subset_iff.mpr ⟨tl.A_edges_mem.mpr ⟨e, heL, hreq, rfl⟩, tl.D_drop_sub⟩
    have hDcard : Dstar.card = tl.Q.card + 1 := by
      rw [Finset.card_insert_of_notMem hqe_notD, tl.D_drop_card]
    let E := tl.A_edges \ Dstar
    have hEcard : E.card + (tl.Q.card + 1) = 2 * tl.L.length := by
      have h1 := Finset.card_sdiff_add_card_eq_card hDsub
      rw [tl.A_edges_card, hDcard] at h1
      exact h1
    have hrest : ∀ col : Fn → Fn, (∀ w ∈ E, col w.1 = col w.2) →
        ∀ u v, Link tl.L u v → col u = col v := by
      intro col same
      have hLe_col : ∀ u v, Link Le u v → col u = col v := by
        have go (m : ℕ) (u v : Fn) (hm : m = tl.L.length - rank tl.L u) (edge : Link Le u v) :
            col u = col v := by
          induction m using Nat.strong_induction_on generalizing u v with
          | ind m ih =>
            have edgeL : Link tl.L u v :=
              let ⟨d, hd, rd, hv⟩ := edge; ⟨d, hLe_sub d hd, rd, hv⟩
            have hve : v ≠ e.1 := hLe_out_ne u v edge
            by_cases hd : (u, v) ∈ Dstar
            swap
            · exact same _ (Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr edgeL, hd⟩)
            have hd' : (u, v) ∈ tl.D_drop := by
              rcases Finset.mem_insert.mp hd with heq | hd'
              · exact (hve (Prod.mk.inj heq).2).elim
              · exact hd'
            obtain ⟨w, hw, heq⟩ := tl.D_drop_mem.mp hd'
            obtain ⟨huw, hvw⟩ := Prod.mk.inj heq
            subst huw; subst hvw
            have hnotb : u ∉ Qbad := by rw [hQempty]; exact Finset.notMem_empty _
            have hrecLe : ReconvLe u := by
              by_contra hno; exact hnotb (Finset.mem_filter.mpr ⟨hw, hno⟩)
            obtain ⟨hw', hc1ne, hc2ne, x, px1, px2⟩ := hrecLe
            have hrec := tl.c1_c2_reconv hw
            have ec2 : Link Le u (tl.c2 hw).1 :=
              ⟨tl.c2 hw, List.mem_filter.mpr ⟨hrec.2.1, decide_eq_true hc2ne⟩, hrec.2.2.2.2.1, rfl⟩
            have hkeep : (u, (tl.c2 hw).1) ∉ Dstar := by
              intro hm'
              rcases Finset.mem_insert.mp hm' with heq' | hm''
              · exact hc2ne (output_unique tl.hr hrec.2.1 heL (Prod.mk.inj heq').2)
              · obtain ⟨w', hw', heq'⟩ := tl.D_drop_mem.mp hm''
                obtain ⟨huw', eq2⟩ := Prod.mk.inj heq'
                subst huw'
                exact hrec.2.2.1 (output_unique tl.hr hrec.1 hrec.2.1 eq2.symm)
            have hcol_c2 : col u = col (tl.c2 hw).1 :=
              same _ (Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr ⟨tl.c2 hw, hrec.2.1, hrec.2.2.2.2.1, rfl⟩, hkeep⟩)
            have later (y : Fn) (ey : Link tl.L u y) (py : Reaches Le y x) : col y = col x := by
              apply reach_color col py
              intro a0 b0 path ab
              have lt := (link_rank tl.hr ey).trans_le (reach_rank tl.hr (reaches_mono hLe_sub path))
              have lb := rank_bound tl.L a0
              exact ih _ (by omega) a0 b0 rfl ab
            have ec2L : Link tl.L u (tl.c2 hw).1 := ⟨tl.c2 hw, hrec.2.1, hrec.2.2.2.2.1, rfl⟩
            exact hcol_c2.trans ((later _ ec2L px2).trans (later _ edgeL px1).symm)
        exact fun u v edge => go _ u v rfl edge
      obtain ⟨z1, t1, hzq, hzt, het⟩ := hstep3
      have hcol_qe : col q = col e.1 := by
        have h1 : col z1 = col q := reach_color col hzq (fun _ _ _ => hLe_col _ _)
        have h2 : col z1 = col t1 := reach_color col hzt (fun _ _ _ => hLe_col _ _)
        have h3 : col e.1 = col t1 := reach_color col het (fun _ _ _ => hLe_col _ _)
        exact h1.symm.trans (h2.trans h3.symm)
      intro u v ⟨d, hd, rd, hdv⟩
      subst hdv
      by_cases hde : d = e
      · subst hde
        rcases he_ops_pq u rd with hu | hu
        · rw [hu]
          have hp_notD : (p, d.1) ∉ Dstar := by
            intro hm
            rcases Finset.mem_insert.mp hm with heq | hm'
            · exact hne_pq (Prod.mk.inj heq).1
            · obtain ⟨w, hw, heq⟩ := tl.D_drop_mem.mp hm'
              have hpw : p = w := (Prod.mk.inj heq).1
              exact (hpure p hpD).2 (tl.q_both (hpw ▸ hw)).2
          exact same _ (Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr ⟨d, hd, hu ▸ rd, rfl⟩, hp_notD⟩)
        · rw [hu]; exact hcol_qe
      · exact hLe_col u d.1 ⟨d, List.mem_filter.mpr ⟨hd, decide_eq_true hde⟩, rd, rfl⟩
    have hbd := tl.restore_lower_bound E hrest
    have hLeq := tl.hL_eq
    omega
  ·
    obtain ⟨x0, hx0_bad, hx0_max⟩ := Qbad.exists_max_image (rank tl.L) hQne
    have hx0Q : x0 ∈ tl.Q := (Finset.mem_filter.mp hx0_bad).1
    let pickDrop (y : Fn) (hy : y ∈ tl.Q) : Fn × Fn :=
      if tl.c1 hy = e then (y, (tl.c2 hy).1) else (y, (tl.c1 hy).1)
    have hpick_fst : ∀ y hy, (pickDrop y hy).1 = y := by
      intro y hy; by_cases h : tl.c1 hy = e <;> simp [pickDrop, h]
    have hpick_ne_e : ∀ y hy, (pickDrop y hy).2 ≠ e.1 := by
      intro y hy
      have hrec := tl.c1_c2_reconv hy
      by_cases h : tl.c1 hy = e
      · simp only [pickDrop, ite_eq_left h]
        intro eq
        exact hrec.2.2.1 (h.trans (output_unique tl.hr hrec.2.1 heL eq).symm)
      · simp only [pickDrop, ite_eq_right h]
        intro eq
        exact h (output_unique tl.hr hrec.1 heL eq)
    have hpick_A : ∀ y hy, pickDrop y hy ∈ tl.A_edges := by
      intro y hy
      have hrec := tl.c1_c2_reconv hy
      by_cases h : tl.c1 hy = e
      · simp only [pickDrop, ite_eq_left h]
        exact tl.A_edges_mem.mpr ⟨tl.c2 hy, hrec.2.1, hrec.2.2.2.2.1, rfl⟩
      · simp only [pickDrop, ite_eq_right h]
        exact tl.A_edges_mem.mpr ⟨tl.c1 hy, hrec.1, hrec.2.2.2.1, rfl⟩
    let D0 : Finset (Fn × Fn) :=
      (tl.Q.erase x0).attach.image fun x => pickDrop x.1 (Finset.mem_erase.mp x.2).2
    have hD0_mem : ∀ w, w ∈ D0 ↔ ∃ (y : Fn) (hy : y ∈ tl.Q), y ≠ x0 ∧ w = pickDrop y hy := by
      intro w
      simp only [D0, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_erase]
      constructor
      · rintro ⟨y, ⟨hne, hy⟩, rfl⟩; exact ⟨y, hy, hne, rfl⟩
      · rintro ⟨y, hy, hne, rfl⟩; exact ⟨y, ⟨hne, hy⟩, rfl⟩
    have hD0_card : D0.card = tl.Q.card - 1 := by
      have hinj : Function.Injective (fun x : {y // y ∈ tl.Q.erase x0} =>
          pickDrop x.1 (Finset.mem_erase.mp x.2).2) := by
        intro a0 b0 h
        have h1 := congrArg Prod.fst h
        rw [hpick_fst, hpick_fst] at h1
        exact Subtype.ext h1
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_erase_of_mem hx0Q]
    let Dstar : Finset (Fn × Fn) := insert (p, e.1) (insert (q, e.1) D0)
    have hq_notD0 : (q, e.1) ∉ D0 := by
      intro hm; obtain ⟨y, hy, _, heq⟩ := (hD0_mem _).mp hm
      exact hpick_ne_e y hy (congrArg Prod.snd heq).symm
    have hp_notD : (p, e.1) ∉ insert (q, e.1) D0 := by
      intro hm
      rcases Finset.mem_insert.mp hm with heq | hm'
      · exact hne_pq (Prod.mk.inj heq).1
      · obtain ⟨y, hy, _, heq⟩ := (hD0_mem _).mp hm'
        exact hpick_ne_e y hy (congrArg Prod.snd heq).symm
    have hDsub : Dstar ⊆ tl.A_edges := by
      refine Finset.insert_subset_iff.mpr ⟨tl.A_edges_mem.mpr ⟨e, heL, hrep, rfl⟩,
        Finset.insert_subset_iff.mpr ⟨tl.A_edges_mem.mpr ⟨e, heL, hreq, rfl⟩, ?_⟩⟩
      intro w hw
      obtain ⟨y, hy, _, rfl⟩ := (hD0_mem w).mp hw
      exact hpick_A y hy
    have hDcard : Dstar.card = tl.Q.card + 1 := by
      rw [Finset.card_insert_of_notMem hp_notD, Finset.card_insert_of_notMem hq_notD0, hD0_card]
      have hpos := Finset.card_pos.mpr ⟨x0, hx0Q⟩
      omega
    let E := tl.A_edges \ Dstar
    have hEcard : E.card + (tl.Q.card + 1) = 2 * tl.L.length := by
      have h1 := Finset.card_sdiff_add_card_eq_card hDsub
      rw [tl.A_edges_card, hDcard] at h1
      exact h1
    have hrest : ∀ col : Fn → Fn, (∀ w ∈ E, col w.1 = col w.2) →
        ∀ u v, Link tl.L u v → col u = col v := by
      intro col same
      have hstep1 : ∀ u v, Link Le u v → rank tl.L x0 < rank tl.L u → col u = col v := by
        have go (m : ℕ) (u v : Fn) (hm : m = tl.L.length - rank tl.L u)
            (edge : Link Le u v) (hrgt : rank tl.L x0 < rank tl.L u) : col u = col v := by
          induction m using Nat.strong_induction_on generalizing u v with
          | ind m ih =>
            have edgeL : Link tl.L u v :=
              let ⟨d, hd, rd, hv⟩ := edge; ⟨d, hLe_sub d hd, rd, hv⟩
            have hve : v ≠ e.1 := hLe_out_ne u v edge
            by_cases hd : (u, v) ∈ Dstar
            swap
            · exact same _ (Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr edgeL, hd⟩)
            have hd0 : (u, v) ∈ D0 := by
              rcases Finset.mem_insert.mp hd with heq | hd'
              · exact (hve (Prod.mk.inj heq).2).elim
              · rcases Finset.mem_insert.mp hd' with heq | hd0
                · exact (hve (Prod.mk.inj heq).2).elim
                · exact hd0
            obtain ⟨y, hy, _, heq⟩ := (hD0_mem _).mp hd0
            have huy : u = y := (congrArg Prod.fst heq).trans (hpick_fst y hy)
            subst huy
            have hu_notb : u ∉ Qbad := fun hb => by have := hx0_max u hb; omega
            have hrecLe : ReconvLe u := by
              by_contra hno; exact hu_notb (Finset.mem_filter.mpr ⟨hy, hno⟩)
            obtain ⟨hy', hc1ne, hc2ne, x, px1, px2⟩ := hrecLe
            have hrec := tl.c1_c2_reconv hy
            have hv_c1 : v = (tl.c1 hy).1 := by
              have h2 := congrArg Prod.snd heq
              simp only [pickDrop, ite_eq_right hc1ne] at h2
              exact h2
            subst hv_c1
            have hkeep : (u, (tl.c2 hy).1) ∉ Dstar := by
              intro hm'
              rcases Finset.mem_insert.mp hm' with heq' | hm''
              · exact hc2ne (output_unique tl.hr hrec.2.1 heL (Prod.mk.inj heq').2)
              · rcases Finset.mem_insert.mp hm'' with heq' | hm0
                · exact hc2ne (output_unique tl.hr hrec.2.1 heL (Prod.mk.inj heq').2)
                · obtain ⟨y', hy', _, heq'⟩ := (hD0_mem _).mp hm0
                  have huy' : u = y' := (congrArg Prod.fst heq').trans (hpick_fst y' hy')
                  subst huy'
                  have h2' := congrArg Prod.snd heq'
                  simp only [pickDrop, ite_eq_right hc1ne] at h2'
                  exact hrec.2.2.1 (output_unique tl.hr hrec.1 hrec.2.1 h2'.symm)
            have hcol_c2 : col u = col (tl.c2 hy).1 :=
              same _ (Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr ⟨tl.c2 hy, hrec.2.1, hrec.2.2.2.2.1, rfl⟩, hkeep⟩)
            have later (z : Fn) (ez : Link tl.L u z) (pz : Reaches Le z x) : col z = col x := by
              apply reach_color col pz
              intro a0 b0 path ab
              have lt := (link_rank tl.hr ez).trans_le (reach_rank tl.hr (reaches_mono hLe_sub path))
              have lb := rank_bound tl.L a0
              exact ih _ (by omega) a0 b0 rfl ab (hrgt.trans lt)
            have ec2L : Link tl.L u (tl.c2 hy).1 := ⟨tl.c2 hy, hrec.2.1, hrec.2.2.2.2.1, rfl⟩
            exact hcol_c2.trans ((later _ ec2L px2).trans (later _ edgeL px1).symm)
        exact fun u v edge hr => go _ u v rfl edge hr
      obtain ⟨_, t0, _, hx0p, hx0q, hx0t, het0⟩ := hQbad_props x0 hx0_bad
      have hfrom_x0 : ∀ z, Reaches Le x0 z → col x0 = col z := by
        intro z hp
        apply reach_color col hp
        intro a0 b0 path ab
        rcases Relation.ReflTransGen.cases_head path with rfl | ⟨w, hw1, hw2⟩
        · have hbne : b0 ≠ e.1 := hLe_out_ne x0 b0 ab
          have hkeep : (x0, b0) ∉ Dstar := by
            intro hm
            rcases Finset.mem_insert.mp hm with heq | hm'
            · exact hbne (Prod.mk.inj heq).2
            · rcases Finset.mem_insert.mp hm' with heq | hm0
              · exact hbne (Prod.mk.inj heq).2
              · obtain ⟨y, hy, hyne, heq⟩ := (hD0_mem _).mp hm0
                exact hyne ((congrArg Prod.fst heq).trans (hpick_fst y hy)).symm
          have abL : Link tl.L x0 b0 := let ⟨d, hd, rd, hv⟩ := ab; ⟨d, hLe_sub d hd, rd, hv⟩
          exact same _ (Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr abL, hkeep⟩)
        · have hlt : rank tl.L x0 < rank tl.L a0 := by
            have h1 := link_rank tl.hr (let ⟨d, hd, rd, hv⟩ := hw1; ⟨d, hLe_sub d hd, rd, hv⟩)
            have h2 := reach_rank tl.hr (reaches_mono hLe_sub hw2)
            omega
          exact hstep1 a0 b0 ab hlt
      have hx0_lt_e : rank tl.L x0 < rank tl.L e.1 :=
        lt_of_le_of_lt (reach_rank tl.hr (reaches_mono hLe_sub hx0p)) (link_rank tl.hr ⟨e, heL, hrep, rfl⟩)
      have he_eq_t0 : col e.1 = col t0 := by
        apply reach_color col het0
        intro a0 b0 path ab
        exact hstep1 a0 b0 ab (lt_of_lt_of_le hx0_lt_e (reach_rank tl.hr (reaches_mono hLe_sub path)))
      have hcol_pe : col p = col e.1 :=
        (hfrom_x0 p hx0p).symm.trans ((hfrom_x0 t0 hx0t).trans he_eq_t0.symm)
      have hcol_qe : col q = col e.1 :=
        (hfrom_x0 q hx0q).symm.trans ((hfrom_x0 t0 hx0t).trans he_eq_t0.symm)
      have goAll (m : ℕ) (u v : Fn) (hm : m = tl.L.length - rank tl.L u) (edge : Link tl.L u v) :
          col u = col v := by
        induction m using Nat.strong_induction_on generalizing u v with
        | ind m ih =>
          by_cases hd : (u, v) ∈ Dstar
          swap
          · exact same _ (Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr edge, hd⟩)
          rcases Finset.mem_insert.mp hd with heq | hd'
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact hcol_pe
          rcases Finset.mem_insert.mp hd' with heq | hd0
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact hcol_qe
          obtain ⟨y, hy, _, heq⟩ := (hD0_mem _).mp hd0
          have huy : u = y := (congrArg Prod.fst heq).trans (hpick_fst y hy)
          subst huy
          have hrec := tl.c1_c2_reconv hy
          obtain ⟨z, p1, p2⟩ := hrec.2.2.2.2.2
          have later (w : Fn) (ew : Link tl.L u w) (pw : Reaches tl.L w z) : col w = col z := by
            apply reach_color col pw
            intro a0 b0 path ab
            have lt := (link_rank tl.hr ew).trans_le (reach_rank tl.hr path)
            have lb := rank_bound tl.L a0
            exact ih _ (by omega) a0 b0 rfl ab
          have ec1L : Link tl.L u (tl.c1 hy).1 := ⟨tl.c1 hy, hrec.1, hrec.2.2.2.1, rfl⟩
          have ec2L : Link tl.L u (tl.c2 hy).1 := ⟨tl.c2 hy, hrec.2.1, hrec.2.2.2.2.1, rfl⟩
          have hlink_e (rdu : Reads e u) : col u = col e.1 := by
            rcases he_ops_pq u rdu with rfl | rfl
            · exact hcol_pe
            · exact hcol_qe
          by_cases hc1e : tl.c1 hy = e
          · have hv2 : v = (tl.c2 hy).1 := by
              have h2 := congrArg Prod.snd heq; simp only [pickDrop, ite_eq_left hc1e] at h2; exact h2
            subst hv2
            have hcol_c1 : col u = col (tl.c1 hy).1 := by rw [hc1e]; exact hlink_e (hc1e ▸ hrec.2.2.2.1)
            exact hcol_c1.trans ((later _ ec1L p1).trans (later _ ec2L p2).symm)
          · have hv1 : v = (tl.c1 hy).1 := by
              have h2 := congrArg Prod.snd heq; simp only [pickDrop, ite_eq_right hc1e] at h2; exact h2
            subst hv1
            have hcol_c2 : col u = col (tl.c2 hy).1 := by
              by_cases hc2e : tl.c2 hy = e
              · rw [hc2e]; exact hlink_e (hc2e ▸ hrec.2.2.2.2.1)
              · have hkeep : (u, (tl.c2 hy).1) ∉ Dstar := by
                  intro hm'
                  rcases Finset.mem_insert.mp hm' with heq' | hm''
                  · exact hc2e (output_unique tl.hr hrec.2.1 heL (Prod.mk.inj heq').2)
                  · rcases Finset.mem_insert.mp hm'' with heq' | hm0
                    · exact hc2e (output_unique tl.hr hrec.2.1 heL (Prod.mk.inj heq').2)
                    · obtain ⟨y', hy', _, heq'⟩ := (hD0_mem _).mp hm0
                      have huy' : u = y' := (congrArg Prod.fst heq').trans (hpick_fst y' hy')
                      subst huy'
                      have h2' := congrArg Prod.snd heq'
                      simp only [pickDrop, ite_eq_right hc1e] at h2'
                      exact hrec.2.2.1 (output_unique tl.hr hrec.1 hrec.2.1 h2'.symm)
                exact same _ (Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr ec2L, hkeep⟩)
            exact hcol_c2.trans ((later _ ec2L p2).trans (later _ ec1L p1).symm)
      exact fun u v edge => goAll _ u v rfl edge
    have hbd := tl.restore_lower_bound E hrest
    have hLeq := tl.hL_eq
    omega

theorem case1_side_deg_gt1 (tl : TightLone)
    (hdegA : ∀ w : Fn, tl.PureA w → ∀ d1 ∈ tl.L, ∀ d2 ∈ tl.L, Reads d1 w → Reads d2 w → d1 = d2)
    {v b1 b2 : Fin tl.N} (hsv : tl.side v = false)
    (h1 : tl.K.Adj v b1) (h2 : tl.K.Adj v b2) (hbne : b1 ≠ b2) :
    ∃ e ∈ tl.L, tl.Both e.1 ∧ ¬ tl.Both e.2.1 ∧ ¬ tl.Both e.2.2.1 ∧
      e.1 (pt v.val) = true ∧
      ∀ a' : Fin tl.N, tl.side a' = false → e.1 (pt a'.val) = true → a' = v := by
  classical
  obtain ⟨D, p, e, sd, hpure, hpD, heL, heout, hrep, hnotP, hbar⟩ := tl.pureA_chain hdegA v hsv
  have he_or : e.2.2.2 = false := by
    cases hop : e.2.2.2
    · rfl
    · exact (tl.case1_cold_and_exit_impossible hdegA hsv h1 h2 hbne sd hpure hpD heL heout hrep hop hbar).elim
  have he_on_v : e.1 (pt v.val) = true := by
    rw [ent_eq tl.hr.1 heL, he_or]
    rcases hrep with h | h <;> simp [bop, h, sd.2 p hpD]
  have he_both : tl.Both e.1 := by
    refine ⟨⟨v, hsv, he_on_v⟩, ?_⟩
    by_contra hnoB
    exact hnotP ⟨⟨v, hsv, he_on_v⟩, hnoB⟩
  have he_uniq_a : ∀ a' : Fin tl.N, tl.side a' = false → e.1 (pt a'.val) = true → a' = v := by
    intro a' hsa' hea'
    by_contra hne'
    have hme := mono_ent tl.hr.1 heL
    have hcross (b : Fin tl.N) (hvb : tl.K.Adj v b) : tl.K.Adj a' b := by
      obtain ⟨t, ht, hton⟩ := bip_bundle_term tl.hb tl.hptf (tl.hbip v b hvb) hvb
      have htout : t ∉ D := fun hm =>
        Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht v).symm.trans (sd.2 _ hm))
      have hton' : t (pr a'.val b.val) = true := by
        apply compare_outside (D := D) (y := pr v.val b.val) (z := pr a'.val b.val) _ tl.L tl.hr.1 _
          t (tl.hb.2.1 t ht) htout hton
        · intro f htr ho hf
          rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
          · exact hf
          · rcases of_decide_eq_true hf with hv' | hb'
            · exact (ho (hv' ▸ sd.1)).elim
            · exact decide_eq_true (Or.inr hb')
        · intro d hd ho
          by_cases hde : d = e
          · exact Or.inl (fun _ => hde ▸ pair_mono_left hme a'.val b.val hea')
          · right; intro u hu rd _; exact (hde (hbar d hd ho u hu rd)).elim
      have hne_sb : tl.side a' ≠ tl.side b := by
        have := tl.hbip v b hvb; rw [hsv] at this; rw [hsa']; exact this
      exact bip_term_edge tl.hb tl.hptf ht hne_sb hton'
    exact noRing4 tl.hf h1 hbne.symm (hcross b1 h1).symm (Ne.symm hne')
      (hcross b2 h2) hbne h2.symm hne'
  have hne_ops : e.2.1 ≠ e.2.2.1 := red_operands_ne tl.hr e heL
  obtain ⟨q, hreq, hne_pq⟩ : ∃ q, Reads e q ∧ p ≠ q := by
    rcases hrep with h | h
    · exact ⟨e.2.2.1, Or.inr rfl, h ▸ hne_ops⟩
    · exact ⟨e.2.1, Or.inl rfl, (h ▸ hne_ops).symm⟩
  have hq_not_both : ¬ tl.Both q := by
    rintro ⟨⟨a', hsa', hqa'⟩, hqB⟩
    have hea' : e.1 (pt a'.val) = true := by
      rw [ent_eq tl.hr.1 heL, he_or]
      rcases hreq with h | h <;> simp [bop, h, hqa']
    have ha'v : a' = v := he_uniq_a a' hsa' hea'
    rw [ha'v] at hqa'
    have hq_notD : q ∉ D := fun hqD => (hpure q hqD).2 hqB
    have hqV : q ∈ tl.V_verts := (tl.A_edges_endpoints (tl.A_edges_mem.mpr ⟨e, heL, hreq, rfl⟩)).1
    have away : Away v.val (fun _ => false) (pt v.val) := fun i hi => by simp [pt, hi]
    have hcut := cut_agree (cone_valid tl.hr.1 q) sd.1 away (fun d hd ho u hu rd => by
      have hde := hbar d (cone_mem.mp hd).1 ho u hu rd
      exfalso
      have hr1 := reach_rank tl.hr (hde ▸ (cone_mem.mp hd).2)
      have hr2 := link_rank tl.hr (show Link tl.L q e.1 from ⟨e, heL, hreq, rfl⟩)
      omega) q (term_source (tl.V_verts_src hqV)) hq_notD
    rw [tl.V_verts_zero_false hqV, hqa'] at hcut
    contradiction
  have hp_not_both : ¬ tl.Both p := fun hb => (hpure p hpD).2 hb.2
  have hnotB1 : ¬ tl.Both e.2.1 := by
    rcases hrep with h | h
    · exact h ▸ hp_not_both
    · rcases hreq with h' | h'
      · exact h' ▸ hq_not_both
      · exact (hne_pq (h.symm.trans h')).elim
  have hnotB2 : ¬ tl.Both e.2.2.1 := by
    rcases hrep with h | h
    · rcases hreq with h' | h'
      · exact (hne_pq (h.symm.trans h')).elim
      · exact h' ▸ hq_not_both
    · exact h ▸ hp_not_both
  exact ⟨e, heL, he_both, hnotB1, hnotB2, he_on_v, he_uniq_a⟩

theorem case1_impossible (tl : TightLone)
    (hdegA : ∀ w : Fn, tl.PureA w → ∀ d1 ∈ tl.L, ∀ d2 ∈ tl.L, Reads d1 w → Reads d2 w → d1 = d2)
    (hdegB : ∀ w : Fn, tl.PureB w → ∀ d1 ∈ tl.L, ∀ d2 ∈ tl.L, Reads d1 w → Reads d2 w → d1 = d2) :
    False := by
  classical
  have hflip_pureA : ∀ w, tl.flip.PureA w ↔ tl.PureB w := by
    intro w
    constructor
    · rintro ⟨⟨b, hsb, hb⟩, hno⟩
      have hsb' : tl.side b = true := by
        change (!tl.side b) = false at hsb
        cases h : tl.side b
        · rw [h] at hsb; contradiction
        · rfl
      refine ⟨⟨b, hsb', hb⟩, ?_⟩
      rintro ⟨a, hsa, ha⟩
      exact hno ⟨a, by change (!tl.side a) = true; rw [hsa]; rfl, ha⟩
    · rintro ⟨⟨b, hsb, hb⟩, hno⟩
      refine ⟨⟨b, by change (!tl.side b) = false; rw [hsb]; rfl, hb⟩, ?_⟩
      rintro ⟨a, hsa, ha⟩
      have hsa' : tl.side a = false := by
        change (!tl.side a) = true at hsa
        cases h : tl.side a
        · rfl
        · rw [h] at hsa; contradiction
      exact hno ⟨a, hsa', ha⟩
  have hflip_both : ∀ w, tl.flip.Both w ↔ tl.Both w := by
    intro w
    constructor
    · rintro ⟨⟨b, hsb, hb⟩, ⟨a, hsa, ha⟩⟩
      have hsb' : tl.side b = true := by
        change (!tl.side b) = false at hsb
        cases h : tl.side b
        · rw [h] at hsb; contradiction
        · rfl
      have hsa' : tl.side a = false := by
        change (!tl.side a) = true at hsa
        cases h : tl.side a
        · rfl
        · rw [h] at hsa; contradiction
      exact ⟨⟨a, hsa', ha⟩, ⟨b, hsb', hb⟩⟩
    · rintro ⟨⟨a, hsa, ha⟩, ⟨b, hsb, hb⟩⟩
      exact ⟨⟨b, by change (!tl.side b) = false; rw [hsb]; rfl, hb⟩,
             ⟨a, by change (!tl.side a) = true; rw [hsa]; rfl, ha⟩⟩
  have hdegB_flip : ∀ w : Fn, tl.flip.PureA w →
      ∀ d1 ∈ tl.flip.L, ∀ d2 ∈ tl.flip.L, Reads d1 w → Reads d2 w → d1 = d2 :=
    fun w hw => hdegB w ((hflip_pureA w).mp hw)
  let Bmin : Finset Ent := tl.L.toFinset.filter fun m =>
    tl.Both m.1 ∧ ¬ tl.Both m.2.1 ∧ ¬ tl.Both m.2.2.1
  have hBmin_ne : Bmin.Nonempty := by
    obtain ⟨t, ht⟩ : ∃ t, t ∈ tl.T := by
      cases h : tl.T
      · exact (tl.T_nonempty h).elim
      · exact ⟨_, List.mem_cons_self⟩
    obtain ⟨wt, hwtL, ewt, _, _, _, _, _⟩ := tl.term_gate ht
    have hboth_ops := tl.term_operands_both ht hwtL ewt
    let AllBoth : Finset Ent := tl.L.toFinset.filter fun m => tl.Both m.1
    have hAll_ne : AllBoth.Nonempty := by
      rcases source_operand tl.hr.1 hwtL (Or.inl rfl) with (⟨c, hc⟩ | ⟨i, hi⟩) | ⟨d, hd, hdeq⟩
      · exact ((red_no_const tl.hr wt hwtL c).1 hc).elim
      · exfalso
        obtain ⟨⟨a, hsa, ha⟩, ⟨b, hsb, hb⟩⟩ := hboth_ops.1
        rw [hi] at ha hb
        have h1 : i = a.val := of_decide_eq_true ha
        have h2 : i = b.val := of_decide_eq_true hb
        have hab : a = b := Fin.ext (h1.symm.trans h2)
        rw [hab, hsb] at hsa; exact Bool.false_ne_true hsa.symm
      · exact ⟨d, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd, hdeq ▸ hboth_ops.1⟩⟩
    obtain ⟨m, hmA, hm_min⟩ := AllBoth.exists_min_image (fun d => rank tl.L d.1) hAll_ne
    obtain ⟨hmL', hmB⟩ := Finset.mem_filter.mp hmA
    have hmL : m ∈ tl.L := List.mem_toFinset.mp hmL'
    have hnot_both_op (u : Fn) (rmu : Reads m u) : ¬ tl.Both u := by
      intro huB
      rcases source_operand tl.hr.1 hmL rmu with (⟨c, hc⟩ | ⟨i, hi⟩) | ⟨d, hd, hdeq⟩
      · rcases rmu with h | h
        · exact (red_no_const tl.hr m hmL c).1 (h.trans hc)
        · exact (red_no_const tl.hr m hmL c).2 (h.trans hc)
      · obtain ⟨⟨a, hsa, ha⟩, ⟨b, hsb, hb⟩⟩ := huB
        rw [hi] at ha hb
        have hab : a = b := Fin.ext ((of_decide_eq_true ha).symm.trans (of_decide_eq_true hb))
        rw [hab, hsb] at hsa; exact Bool.false_ne_true hsa.symm
      · have hdA : d ∈ AllBoth := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd, hdeq ▸ huB⟩
        have hle := hm_min d hdA
        have hlt := link_rank tl.hr (show Link tl.L d.1 m.1 from ⟨m, hmL, hdeq ▸ rmu, rfl⟩)
        omega
    exact ⟨m, Finset.mem_filter.mpr ⟨hmL', hmB, hnot_both_op _ (Or.inl rfl), hnot_both_op _ (Or.inr rfl)⟩⟩
  have hBmin_struct : ∀ m ∈ Bmin, m ∈ tl.L ∧ m.2.2.2 = false ∧
      ∃ pA pB : Fn, Reads m pA ∧ Reads m pB ∧ tl.PureA pA ∧ tl.PureB pB := by
    intro m hm
    obtain ⟨hmL', hmB, hn1, hn2⟩ := Finset.mem_filter.mp hm
    have hmL : m ∈ tl.L := List.mem_toFinset.mp hmL'
    have hmor : m.2.2.2 = false := by
      cases hop : m.2.2.2
      · rfl
      · exfalso
        obtain ⟨⟨a, hsa, ha⟩, ⟨b, hsb, hb⟩⟩ := hmB
        rw [ent_eq tl.hr.1 hmL, hop] at ha hb
        simp only [bop, ite_true, Bool.and_eq_true] at ha hb
        exact hn1 ⟨⟨a, hsa, ha.1⟩, ⟨b, hsb, hb.1⟩⟩
    obtain ⟨⟨a, hsa, ha⟩, ⟨b, hsb, hb⟩⟩ := hmB
    rw [ent_eq tl.hr.1 hmL, hmor] at ha hb
    simp only [bop, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at ha hb
    rcases ha with ha1 | ha2
    · have hP1 : tl.PureA m.2.1 := ⟨⟨a, hsa, ha1⟩, fun hB => hn1 ⟨⟨a, hsa, ha1⟩, hB⟩⟩
      have hb2 : m.2.2.1 (pt b.val) = true := hb.resolve_left (fun h => hP1.2 ⟨b, hsb, h⟩)
      have hP2 : tl.PureB m.2.2.1 := ⟨⟨b, hsb, hb2⟩, fun hA => hn2 ⟨hA, ⟨b, hsb, hb2⟩⟩⟩
      exact ⟨hmL, hmor, m.2.1, m.2.2.1, Or.inl rfl, Or.inr rfl, hP1, hP2⟩
    · have hP2 : tl.PureA m.2.2.1 := ⟨⟨a, hsa, ha2⟩, fun hB => hn2 ⟨⟨a, hsa, ha2⟩, hB⟩⟩
      have hb1 : m.2.1 (pt b.val) = true := hb.resolve_right (fun h => hP2.2 ⟨b, hsb, h⟩)
      have hP1 : tl.PureB m.2.1 := ⟨⟨b, hsb, hb1⟩, fun hA => hn1 ⟨hA, ⟨b, hsb, hb1⟩⟩⟩
      exact ⟨hmL, hmor, m.2.2.1, m.2.1, Or.inr rfl, Or.inl rfl, hP2, hP1⟩
  have hchain_A : ∀ m ∈ Bmin, ∀ a : Fin tl.N, tl.side a = false → m.1 (pt a.val) = true →
      ∃ D : Finset Fn, Side a.val D ∧ (∀ x ∈ D, tl.PureA x) ∧ Barrier tl.L D m := by
    intro m hm a hsa hma
    obtain ⟨hmL, hmor, pA, pB, rA, rB, hPA, hPB⟩ := hBmin_struct m hm
    obtain ⟨D, p', e', sd, hpure, _, he'L, _, _, hnotP', hbar'⟩ := tl.pureA_chain hdegA a hsa
    have hne_AB : pA ≠ pB := fun eq => let ⟨a0, h0, h1⟩ := hPA.1; hPB.2 ⟨a0, h0, eq ▸ h1⟩
    have hpAa : pA (pt a.val) = true := by
      rw [ent_eq tl.hr.1 hmL, hmor] at hma
      simp only [bop, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hma
      rcases rA with hA | hA <;> rcases rB with hB | hB
      · exact (hne_AB (hA.symm.trans hB)).elim
      · exact hma.elim (hA ▸ id) (fun h => (hPB.2 ⟨a, hsa, hB ▸ h⟩).elim)
      · exact hma.elim (fun h => (hPB.2 ⟨a, hsa, hB ▸ h⟩).elim) (hA ▸ id)
      · exact (hne_AB (hA.symm.trans hB)).elim
    have hpAV : pA ∈ tl.V_verts := (tl.A_edges_endpoints (tl.A_edges_mem.mpr ⟨m, hmL, rA, rfl⟩)).1
    have hpAD : pA ∈ D := tl.pureA_mem_chain sd he'L hnotP' hbar' hpAV hPA hpAa
    have hmout : m.1 ∉ D := fun hmD => (hpure m.1 hmD).2 (Finset.mem_filter.mp hm).2.1.2
    have hme' : m = e' := hbar' m hmL hmout pA hpAD rA
    exact ⟨D, sd, hpure, hme' ▸ hbar'⟩
  have hchain_B : ∀ m ∈ Bmin, ∀ b : Fin tl.N, tl.side b = true → m.1 (pt b.val) = true →
      ∃ D : Finset Fn, Side b.val D ∧ (∀ x ∈ D, tl.PureB x) ∧ Barrier tl.L D m := by
    intro m hm b hsb hmb
    obtain ⟨hmL, hmor, pA, pB, rA, rB, hPA, hPB⟩ := hBmin_struct m hm
    have hne_AB : pA ≠ pB := fun eq => let ⟨a0, h0, h1⟩ := hPA.1; hPB.2 ⟨a0, h0, eq ▸ h1⟩
    have hsb_f : tl.flip.side b = false := by change (!tl.side b) = false; rw [hsb]; rfl
    obtain ⟨D, p', e', sd, hpure, _, he'L, _, _, hnotP', hbar'⟩ := tl.flip.pureA_chain hdegB_flip b hsb_f
    have hpBb : pB (pt b.val) = true := by
      rw [ent_eq tl.hr.1 hmL, hmor] at hmb
      simp only [bop, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hmb
      rcases rA with hA | hA <;> rcases rB with hB | hB
      · exact (hne_AB (hA.symm.trans hB)).elim
      · exact hmb.elim (fun h => (hPA.2 ⟨b, hsb, hA ▸ h⟩).elim) (hB ▸ id)
      · exact hmb.elim (hB ▸ id) (fun h => (hPA.2 ⟨b, hsb, hA ▸ h⟩).elim)
      · exact (hne_AB (hA.symm.trans hB)).elim
    have hpBV : pB ∈ tl.flip.V_verts :=
      (tl.flip.A_edges_endpoints (tl.flip.A_edges_mem.mpr ⟨m, hmL, rB, rfl⟩)).1
    have hpBD : pB ∈ D := tl.flip.pureA_mem_chain sd he'L hnotP' hbar' hpBV ((hflip_pureA pB).mpr hPB) hpBb
    have hmout : m.1 ∉ D := fun hmD =>
      ((hflip_pureA m.1).mp (hpure m.1 hmD)).2 (Finset.mem_filter.mp hm).2.1.1
    have hme' : m = e' := hbar' m hmL hmout pB hpBD rB
    exact ⟨D, sd, fun x hx => (hflip_pureA x).mp (hpure x hx), hme' ▸ hbar'⟩
  let aM (m : Ent) : Fin tl.N :=
    if h : m ∈ Bmin then ((Finset.mem_filter.mp h).2.1.1).choose else ⟨0, by have := tl.h2N; omega⟩
  let bM (m : Ent) : Fin tl.N :=
    if h : m ∈ Bmin then ((Finset.mem_filter.mp h).2.1.2).choose else ⟨0, by have := tl.h2N; omega⟩
  have haM_spec : ∀ m ∈ Bmin, tl.side (aM m) = false ∧ m.1 (pt (aM m).val) = true := by
    intro m hm; simp only [aM, dite_eq_left hm]; exact ((Finset.mem_filter.mp hm).2.1.1).choose_spec
  have hbM_spec : ∀ m ∈ Bmin, tl.side (bM m) = true ∧ m.1 (pt (bM m).val) = true := by
    intro m hm; simp only [bM, dite_eq_left hm]; exact ((Finset.mem_filter.mp hm).2.1.2).choose_spec
  have haM_inj : ∀ m1 ∈ Bmin, ∀ m2 ∈ Bmin, aM m1 = aM m2 → m1 = m2 := by
    intro m1 hm1 m2 hm2 heq
    obtain ⟨hm2L, _, pA2, _, rA2, _, hPA2, _⟩ := hBmin_struct m2 hm2
    obtain ⟨D1, sd1, hpure1, hbar1⟩ := hchain_A m1 hm1 (aM m1) (haM_spec m1 hm1).1 (haM_spec m1 hm1).2
    obtain ⟨D2, sd2, _, hbar2⟩ := hchain_A m2 hm2 (aM m2) (haM_spec m2 hm2).1 (haM_spec m2 hm2).2
    have h1 := tl.pureA_chain hdegA (aM m1) (haM_spec m1 hm1).1
    have hpA2_on : pA2 (pt (aM m1).val) = true := by
      rw [heq]
      have hm2a := (haM_spec m2 hm2).2
      obtain ⟨hm2L', hmor2, pA2', pB2', rA2', rB2', hPA2', hPB2'⟩ := hBmin_struct m2 hm2
      rw [ent_eq tl.hr.1 hm2L, (hBmin_struct m2 hm2).2.1] at hm2a
      simp only [bop, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hm2a
      obtain ⟨_, _, _, pB2, _, rB2, _, hPB2⟩ := hBmin_struct m2 hm2
      have hne_ops := red_operands_ne tl.hr m2 hm2L
      rcases rA2 with hA | hA
      · refine hm2a.elim (hA ▸ id) (fun h => ?_)
        have hm2_n2 : ¬ tl.Both m2.2.2.1 := (Finset.mem_filter.mp hm2).2.2.2
        have h2B : tl.HasB m2.2.2.1 := by
          obtain ⟨b2, hsb2, hm2b⟩ := (Finset.mem_filter.mp hm2).2.1.2
          rw [ent_eq tl.hr.1 hm2L, (hBmin_struct m2 hm2).2.1] at hm2b
          simp only [bop, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hm2b
          exact ⟨b2, hsb2, hm2b.resolve_left (fun hb1 => hPA2.2 ⟨b2, hsb2, hA ▸ hb1⟩)⟩
        exact (hm2_n2 ⟨⟨aM m2, (haM_spec m2 hm2).1, h⟩, h2B⟩).elim
      · refine hm2a.elim (fun h => ?_) (hA ▸ id)
        have hm2_n1 : ¬ tl.Both m2.2.1 := (Finset.mem_filter.mp hm2).2.2.1
        have h1B : tl.HasB m2.2.1 := by
          obtain ⟨b2, hsb2, hm2b⟩ := (Finset.mem_filter.mp hm2).2.1.2
          rw [ent_eq tl.hr.1 hm2L, (hBmin_struct m2 hm2).2.1] at hm2b
          simp only [bop, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hm2b
          exact ⟨b2, hsb2, hm2b.resolve_right (fun hb2 => hPA2.2 ⟨b2, hsb2, hA ▸ hb2⟩)⟩
        exact (hm2_n1 ⟨⟨aM m2, (haM_spec m2 hm2).1, h⟩, h1B⟩).elim
    have hpA2V : pA2 ∈ tl.V_verts := (tl.A_edges_endpoints (tl.A_edges_mem.mpr ⟨m2, hm2L, rA2, rfl⟩)).1
    have hm1L : m1 ∈ tl.L := (hBmin_struct m1 hm1).1
    have hnotP1 : ¬ tl.PureA m1.1 := fun h => h.2 (Finset.mem_filter.mp hm1).2.1.2
    have hpA2_in : pA2 ∈ D1 := tl.pureA_mem_chain sd1 hm1L hnotP1 hbar1 hpA2V hPA2 hpA2_on
    have hm2_out : m2.1 ∉ D1 := fun hmD => (hpure1 m2.1 hmD).2 (Finset.mem_filter.mp hm2).2.1.2
    exact (hbar1 m2 hm2L hm2_out pA2 hpA2_in rA2).symm
  have hbM_inj : ∀ m1 ∈ Bmin, ∀ m2 ∈ Bmin, bM m1 = bM m2 → m1 = m2 := by
    intro m1 hm1 m2 hm2 heq
    obtain ⟨hm2L, hmor2, _, pB2, _, rB2, _, hPB2⟩ := hBmin_struct m2 hm2
    obtain ⟨D1, sd1, hpure1, hbar1⟩ := hchain_B m1 hm1 (bM m1) (hbM_spec m1 hm1).1 (hbM_spec m1 hm1).2
    have hpB2_on : pB2 (pt (bM m1).val) = true := by
      rw [heq]
      have hm2b := (hbM_spec m2 hm2).2
      rw [ent_eq tl.hr.1 hm2L, hmor2] at hm2b
      simp only [bop, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hm2b
      rcases rB2 with hB | hB
      · refine hm2b.elim (hB ▸ id) (fun h => ?_)
        have hm2_n2 : ¬ tl.Both m2.2.2.1 := (Finset.mem_filter.mp hm2).2.2.2
        have h2A : tl.HasA m2.2.2.1 := by
          obtain ⟨a2, hsa2, hm2a⟩ := (Finset.mem_filter.mp hm2).2.1.1
          rw [ent_eq tl.hr.1 hm2L, hmor2] at hm2a
          simp only [bop, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hm2a
          exact ⟨a2, hsa2, hm2a.resolve_left (fun ha1 => hPB2.2 ⟨a2, hsa2, hB ▸ ha1⟩)⟩
        exact (hm2_n2 ⟨h2A, ⟨bM m2, (hbM_spec m2 hm2).1, h⟩⟩).elim
      · refine hm2b.elim (fun h => ?_) (hB ▸ id)
        have hm2_n1 : ¬ tl.Both m2.2.1 := (Finset.mem_filter.mp hm2).2.2.1
        have h1A : tl.HasA m2.2.1 := by
          obtain ⟨a2, hsa2, hm2a⟩ := (Finset.mem_filter.mp hm2).2.1.1
          rw [ent_eq tl.hr.1 hm2L, hmor2] at hm2a
          simp only [bop, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hm2a
          exact ⟨a2, hsa2, hm2a.resolve_right (fun ha2 => hPB2.2 ⟨a2, hsa2, hB ▸ ha2⟩)⟩
        exact (hm2_n1 ⟨h1A, ⟨bM m2, (hbM_spec m2 hm2).1, h⟩⟩).elim
    have hpB2V : pB2 ∈ tl.flip.V_verts :=
      (tl.flip.A_edges_endpoints (tl.flip.A_edges_mem.mpr ⟨m2, hm2L, rB2, rfl⟩)).1
    have hm1L : m1 ∈ tl.L := (hBmin_struct m1 hm1).1
    have hnotP1 : ¬ tl.flip.PureA m1.1 := fun h =>
      ((hflip_pureA m1.1).mp h).2 (Finset.mem_filter.mp hm1).2.1.1
    have hpB2_in : pB2 ∈ D1 :=
      tl.flip.pureA_mem_chain sd1 hm1L hnotP1 hbar1 hpB2V ((hflip_pureA pB2).mpr hPB2) hpB2_on
    have hm2_out : m2.1 ∉ D1 := fun hmD => (hpure1 m2.1 hmD).2 (Finset.mem_filter.mp hm2).2.1.1
    exact (hbar1 m2 hm2L hm2_out pB2 hpB2_in rB2).symm
  let SA : Finset (Fin tl.N) := Bmin.image aM
  let SB : Finset (Fin tl.N) := Bmin.image bM
  let S : Finset (Fin tl.N) := SA ∪ SB
  have hdisj : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp hvA
    obtain ⟨m2, hm2, heq⟩ := Finset.mem_image.mp hvB
    have h1 := (haM_spec m1 hm1).1
    have h2 := (hbM_spec m2 hm2).1
    rw [heq] at h2; rw [h1] at h2; exact Bool.false_ne_true h2
  have hScard : S.card = 2 * Bmin.card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn (fun x hx y hy h => haM_inj x hx y hy h),
      Finset.card_image_of_injOn (fun x hx y hy h => hbM_inj x hx y hy h)]
    omega
  have hno_intra : ∀ m ∈ Bmin, ¬ tl.K.Adj (aM m) (bM m) := by
    intro m hm hadj
    obtain ⟨Da, sda, _, hbara⟩ := hchain_A m hm (aM m) (haM_spec m hm).1 (haM_spec m hm).2
    obtain ⟨Db, sdb, _, hbarb⟩ := hchain_B m hm (bM m) (hbM_spec m hm).1 (hbM_spec m hm).2
    obtain ⟨t, ht, hton⟩ := bip_bundle_term tl.hb tl.hptf (tl.hbip _ _ hadj) hadj
    have htout : t ∉ Da ∪ Db := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht (aM m)).symm.trans (sda.2 _ h))
      · exact Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht (bM m)).symm.trans (sdb.2 _ h))
    have ht_on_a : t (pt (aM m).val) = true := by
      apply compare_outside (D := Da ∪ Db) (y := pr (aM m).val (bM m).val) (z := pt (aM m).val)
        _ tl.L tl.hr.1 _ t (tl.hb.2.1 t ht) htout hton
      · intro f htr ho hf
        rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
        · exact hf
        · rcases of_decide_eq_true hf with ha' | hb'
          · exact (ho (Finset.mem_union_left _ (ha' ▸ sda.1))).elim
          · exact (ho (Finset.mem_union_right _ (hb' ▸ sdb.1))).elim
      · intro d hd ho
        by_cases hdm : d = m
        · exact Or.inl (fun _ => hdm ▸ (haM_spec m hm).2)
        · right; intro v hv rd _
          rcases Finset.mem_union.mp hv with hvA | hvB
          · exact (hdm (hbara d hd (fun h => ho (Finset.mem_union_left _ h)) v hvA rd)).elim
          · exact (hdm (hbarb d hd (fun h => ho (Finset.mem_union_right _ h)) v hvB rd)).elim
    rw [bip_term_off tl.hb tl.hptf ht (aM m)] at ht_on_a
    exact Bool.false_ne_true ht_on_a
  have hsymm_pair : ∀ m1 ∈ Bmin, ∀ m2 ∈ Bmin,
      tl.K.Adj (aM m1) (bM m2) → tl.K.Adj (aM m2) (bM m1) := by
    intro m1 hm1 m2 hm2 hadj
    obtain ⟨Da1, sda1, _, hbara1⟩ := hchain_A m1 hm1 (aM m1) (haM_spec m1 hm1).1 (haM_spec m1 hm1).2
    obtain ⟨Db2, sdb2, _, hbarb2⟩ := hchain_B m2 hm2 (bM m2) (hbM_spec m2 hm2).1 (hbM_spec m2 hm2).2
    obtain ⟨t, ht, hton⟩ := bip_bundle_term tl.hb tl.hptf (tl.hbip _ _ hadj) hadj
    have htout : t ∉ Da1 ∪ Db2 := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht (aM m1)).symm.trans (sda1.2 _ h))
      · exact Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht (bM m2)).symm.trans (sdb2.2 _ h))
    have hm1_on : m1.1 (pr (aM m2).val (bM m1).val) = true :=
      pair_mono_right (mono_ent tl.hr.1 (hBmin_struct m1 hm1).1) _ _ (hbM_spec m1 hm1).2
    have hm2_on : m2.1 (pr (aM m2).val (bM m1).val) = true :=
      pair_mono_left (mono_ent tl.hr.1 (hBmin_struct m2 hm2).1) _ _ (haM_spec m2 hm2).2
    have hton' : t (pr (aM m2).val (bM m1).val) = true := by
      apply compare_outside (D := Da1 ∪ Db2)
        (y := pr (aM m1).val (bM m2).val) (z := pr (aM m2).val (bM m1).val)
        _ tl.L tl.hr.1 _ t (tl.hb.2.1 t ht) htout hton
      · intro f htr ho hf
        rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
        · exact hf
        · rcases of_decide_eq_true hf with ha' | hb'
          · exact (ho (Finset.mem_union_left _ (ha' ▸ sda1.1))).elim
          · exact (ho (Finset.mem_union_right _ (hb' ▸ sdb2.1))).elim
      · intro d hd ho
        by_cases hd1 : d = m1
        · exact Or.inl (fun _ => hd1 ▸ hm1_on)
        by_cases hd2 : d = m2
        · exact Or.inl (fun _ => hd2 ▸ hm2_on)
        · right; intro v hv rd _
          rcases Finset.mem_union.mp hv with hvA | hvB
          · exact (hd1 (hbara1 d hd (fun h => ho (Finset.mem_union_left _ h)) v hvA rd)).elim
          · exact (hd2 (hbarb2 d hd (fun h => ho (Finset.mem_union_right _ h)) v hvB rd)).elim
    have hne_s : tl.side (aM m2) ≠ tl.side (bM m1) := by
      rw [(haM_spec m2 hm2).1, (hbM_spec m1 hm1).1]; decide
    exact bip_term_edge tl.hb tl.hptf ht hne_s hton'
  have hdeg_out : ∀ v : Fin tl.N, v ∉ S → ∀ u1 u2 : Fin tl.N,
      tl.K.Adj v u1 → tl.K.Adj v u2 → u1 = u2 := by
    intro v hvS u1 u2 h1 h2
    by_contra hne
    cases hsv : tl.side v
    · obtain ⟨e, heL, heB, hn1, hn2, hev, huniq⟩ := tl.case1_side_deg_gt1 hdegA hsv h1 h2 hne
      have he_mem : e ∈ Bmin := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr heL, heB, hn1, hn2⟩
      have hva : aM e = v := huniq (aM e) (haM_spec e he_mem).1 (haM_spec e he_mem).2
      exact hvS (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he_mem, hva⟩))
    · have hsv_f : tl.flip.side v = false := by change (!tl.side v) = false; rw [hsv]; rfl
      obtain ⟨e, heL, heB, hn1, hn2, hev, huniq⟩ := tl.flip.case1_side_deg_gt1 hdegB_flip hsv_f h1 h2 hne
      have he_mem : e ∈ Bmin := Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr heL, (hflip_both e.1).mp heB,
         fun h => hn1 ((hflip_both e.2.1).mpr h), fun h => hn2 ((hflip_both e.2.2.1).mpr h)⟩
      have hvb : bM e = v :=
        huniq (bM e) (by change (!tl.side (bM e)) = false; rw [(hbM_spec e he_mem).1]; rfl) (hbM_spec e he_mem).2
      exact hvS (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he_mem, hvb⟩))
  let eS : Fin S.card ≃ {v : Fin tl.N // v ∈ S} := S.equivFin.symm
  let emb : Fin S.card → Fin tl.N := fun i => (eS i).1
  have hemb_mem : ∀ i : Fin S.card, emb i ∈ S := fun i => (eS i).2
  have hemb_inj : Function.Injective emb := fun i j h => eS.injective (Subtype.ext h)
  let KS : SimpleGraph (Fin S.card) := {
    Adj := fun i j => tl.K.Adj (emb i) (emb j)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => tl.K.irrefl h⟩
  }
  have hKS_forest : Forest KS := fun U hU => by
    obtain ⟨v, hv, hleaf⟩ := tl.hf (U.image emb) (hU.image emb)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨u, hu, fun a ha b hb hua hub =>
      hemb_inj (hleaf _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) hua hub)⟩
  have hKS_conn : ∀ i j : Fin S.card, GReach KS i j := by
    have of_reach : ∀ {a b : Fin tl.N}, GReach tl.K a b →
        ∃ n : ℕ, ∃ f : ℕ → Fin tl.N, f 0 = a ∧ f n = b ∧ ∀ r < n, tl.K.Adj (f r) (f (r + 1)) := by
      intro a b h
      induction h with
      | refl => exact ⟨0, fun _ => a, rfl, rfl, fun _ hi => by omega⟩
      | @tail b' c' _ step ih =>
        obtain ⟨n, f, h0, hn, hadj⟩ := ih
        refine ⟨n + 1, fun r => if r ≤ n then f r else c', by simp [h0], by simp, fun r hr => ?_⟩
        by_cases hlt : r < n
        · simp only [show r ≤ n by omega, ↓reduceIte, show r + 1 ≤ n by omega]; exact hadj r hlt
        · have hreq : r = n := by omega
          rw [hreq]; simp only [le_refl, ↓reduceIte, show ¬ (n + 1 ≤ n) by omega, hn]; exact step
    have go : ∀ n : ℕ, ∀ f : ℕ → Fin tl.N, (∀ r < n, tl.K.Adj (f r) (f (r + 1))) →
        ∀ (h0 : f 0 ∈ S) (hn : f n ∈ S),
          GReach KS (eS.symm ⟨f 0, h0⟩) (eS.symm ⟨f n, hn⟩) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro f hadj h0 hn
        by_cases hex : ∃ r, r < n ∧ f r ∉ S
        · obtain ⟨r, hr, hfr⟩ := hex
          have hr0 : 0 < r := by
            by_contra h0r
            have hr_eq : r = 0 := by omega
            exact hfr (hr_eq ▸ h0)
          have hprev : f (r - 1) = f (r + 1) := by
            apply hdeg_out (f r) hfr
            · have := hadj (r - 1) (by omega)
              rw [show r - 1 + 1 = r by omega] at this; exact this.symm
            · exact hadj r hr
          let g : ℕ → Fin tl.N := fun t => if t ≤ r - 1 then f t else f (t + 2)
          have hg0 : g 0 = f 0 := by simp [g]
          have hgn : g (n - 2) = f n := by
            by_cases hle : n - 2 ≤ r - 1
            · have hnr : r + 1 = n := by omega
              have hle' : n - 2 = r - 1 := by omega
              simp only [g, hle', le_refl, ↓reduceIte, hprev, hnr]
            · simp only [g, ite_eq_right hle]; rw [show n - 2 + 2 = n by omega]
          have hgh0 : g 0 ∈ S := hg0.symm ▸ h0
          have hghn : g (n - 2) ∈ S := hgn.symm ▸ hn
          have hrec := ih (n - 2) (by omega) g (fun t ht => by
            by_cases h1 : t + 1 ≤ r - 1
            · simp only [g, show t ≤ r - 1 by omega, ↓reduceIte, h1]; exact hadj t (by omega)
            · by_cases h2 : t ≤ r - 1
              · have hteq : t = r - 1 := by omega
                subst hteq
                simp only [g, le_refl, ↓reduceIte, h1, hprev]
                rw [show r - 1 + 1 + 2 = r + 2 by omega]
                exact hadj (r + 1) (by omega)
              · simp only [g, h2, ↓reduceIte, show ¬ (t + 1 ≤ r - 1) by omega]
                rw [show t + 1 + 2 = t + 2 + 1 by omega]
                exact hadj (t + 2) (by omega)) hgh0 hghn
          have heq0 : (⟨g 0, hgh0⟩ : {v // v ∈ S}) = ⟨f 0, h0⟩ := Subtype.ext hg0
          have heqn : (⟨g (n - 2), hghn⟩ : {v // v ∈ S}) = ⟨f n, hn⟩ := Subtype.ext hgn
          rw [heq0, heqn] at hrec; exact hrec
        · have hall : ∀ r ≤ n, f r ∈ S := by
            intro r hr
            by_cases hlt : r < n
            · by_contra hno; exact hex ⟨r, hlt, hno⟩
            · exact (show r = n by omega) ▸ hn
          have hbuild : ∀ k (hk : k ≤ n),
              GReach KS (eS.symm ⟨f 0, h0⟩) (eS.symm ⟨f k, hall k hk⟩) := by
            intro k
            induction k with
            | zero => intro _; exact Relation.ReflTransGen.refl
            | succ k ihk =>
              intro hk
              refine (ihk (by omega)).tail ?_
              change tl.K.Adj (eS (eS.symm ⟨f k, hall k (by omega)⟩)).1
                              (eS (eS.symm ⟨f (k + 1), hall (k + 1) hk⟩)).1
              simp only [Equiv.apply_symm_apply]
              exact hadj k (by omega)
          exact hbuild n le_rfl
    intro i j
    obtain ⟨n, f, h0, hn, hadj⟩ := of_reach (tl.hconn (emb i) (emb j))
    have h0S : f 0 ∈ S := h0.symm ▸ hemb_mem i
    have hnS : f n ∈ S := hn.symm ▸ hemb_mem j
    have hr := go n f hadj h0S hnS
    have hi : eS.symm ⟨f 0, h0S⟩ = i := by
      apply eS.injective; simp only [Equiv.apply_symm_apply]; exact Subtype.ext h0
    have hj : eS.symm ⟨f n, hnS⟩ = j := by
      apply eS.injective; simp only [Equiv.apply_symm_apply]; exact Subtype.ext hn
    rw [hi, hj] at hr; exact hr
  let swapV (v : Fin tl.N) : Fin tl.N :=
    if hA : ∃ m ∈ Bmin, v = aM m then bM hA.choose
    else if hB : ∃ m ∈ Bmin, v = bM m then aM hB.choose
    else v
  have hswap_aM : ∀ m ∈ Bmin, swapV (aM m) = bM m := by
    intro m hm
    have hA : ∃ m' ∈ Bmin, aM m = aM m' := ⟨m, hm, rfl⟩
    simp only [swapV, dite_eq_left hA]
    have hspec := hA.choose_spec
    exact congrArg bM (haM_inj _ hspec.1 _ hm hspec.2.symm)
  have hswap_bM : ∀ m ∈ Bmin, swapV (bM m) = aM m := by
    intro m hm
    have hnoA : ¬ ∃ m' ∈ Bmin, bM m = aM m' := by
      rintro ⟨m', hm', heq⟩
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_image.mpr ⟨m', hm', heq.symm⟩) (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
    have hB : ∃ m' ∈ Bmin, bM m = bM m' := ⟨m, hm, rfl⟩
    simp only [swapV, dite_eq_right hnoA, dite_eq_left hB]
    have hspec := hB.choose_spec
    exact congrArg aM (hbM_inj _ hspec.1 _ hm hspec.2.symm)
  have hswap_mem : ∀ v ∈ S, swapV v ∈ S := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvA | hvB
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hvA
      rw [hswap_aM m hm]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hvB
      rw [hswap_bM m hm]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
  have hswap_inv : ∀ v ∈ S, swapV (swapV v) = v := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvA | hvB
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hvA
      rw [hswap_aM m hm, hswap_bM m hm]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hvB
      rw [hswap_bM m hm, hswap_aM m hm]
  have hswap_adj : ∀ x ∈ S, ∀ y ∈ S, tl.K.Adj x y → tl.K.Adj (swapV x) (swapV y) := by
    intro x hx y hy hadj
    rcases Finset.mem_union.mp hx with hxA | hxB <;> rcases Finset.mem_union.mp hy with hyA | hyB
    · obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp hxA
      obtain ⟨m2, hm2, rfl⟩ := Finset.mem_image.mp hyA
      have := tl.hbip _ _ hadj; rw [(haM_spec m1 hm1).1, (haM_spec m2 hm2).1] at this; exact (this rfl).elim
    · obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp hxA
      obtain ⟨m2, hm2, rfl⟩ := Finset.mem_image.mp hyB
      rw [hswap_aM m1 hm1, hswap_bM m2 hm2]
      exact (hsymm_pair m1 hm1 m2 hm2 hadj).symm
    · obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp hxB
      obtain ⟨m2, hm2, rfl⟩ := Finset.mem_image.mp hyA
      rw [hswap_bM m1 hm1, hswap_aM m2 hm2]
      exact hsymm_pair m2 hm2 m1 hm1 hadj.symm
    · obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp hxB
      obtain ⟨m2, hm2, rfl⟩ := Finset.mem_image.mp hyB
      have := tl.hbip _ _ hadj; rw [(hbM_spec m1 hm1).1, (hbM_spec m2 hm2).1] at this; exact (this rfl).elim
  let swapFin (i : Fin S.card) : Fin S.card := eS.symm ⟨swapV (emb i), hswap_mem _ (hemb_mem i)⟩
  have hswapFin_emb : ∀ i, emb (swapFin i) = swapV (emb i) := fun i => by
    simp only [emb, swapFin, Equiv.apply_symm_apply]
  have hswapFin_inv : ∀ i, swapFin (swapFin i) = i := fun i => by
    apply hemb_inj; rw [hswapFin_emb, hswapFin_emb, hswap_inv _ (hemb_mem i)]
  have hswapFin_ne : ∀ i, swapFin i ≠ i := by
    intro i heq
    have hv := congrArg emb heq; rw [hswapFin_emb] at hv
    rcases Finset.mem_union.mp (hemb_mem i) with hA | hB
    · obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp hA
      rw [← hm_eq, hswap_aM m hm] at hv
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_image.mpr ⟨m, hm, rfl⟩) (hv ▸ Finset.mem_image.mpr ⟨m, hm, rfl⟩)
    · obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp hB
      rw [← hm_eq, hswap_bM m hm] at hv
      exact Finset.disjoint_left.mp hdisj
        (hv ▸ Finset.mem_image.mpr ⟨m, hm, rfl⟩) (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
  have heven : KS.edgeFinset.card % 2 = 0 := by
    apply even_card_of_fpf_involution KS.edgeFinset (Sym2.map swapFin)
    · intro e he
      refine Sym2.inductionOn e (fun i j hij => ?_) he
      rw [SimpleGraph.mem_edgeFinset] at hij ⊢
      change tl.K.Adj (emb (swapFin i)) (emb (swapFin j))
      rw [hswapFin_emb, hswapFin_emb]
      exact hswap_adj _ (hemb_mem i) _ (hemb_mem j) hij
    · intro e _
      refine Sym2.inductionOn e (fun i j => ?_)
      change s(swapFin (swapFin i), swapFin (swapFin j)) = s(i, j)
      rw [hswapFin_inv, hswapFin_inv]
    · intro e he
      refine Sym2.inductionOn e (fun i j hij hfix => ?_) he
      rw [SimpleGraph.mem_edgeFinset] at hij
      change s(swapFin i, swapFin j) = s(i, j) at hfix
      rw [Sym2.eq_iff] at hfix
      rcases hfix with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hswapFin_ne i h1
      · have hjv : emb j = swapV (emb i) := by rw [← h1, hswapFin_emb]
        rcases Finset.mem_union.mp (hemb_mem i) with hA | hB
        · obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp hA
          change tl.K.Adj (emb i) (emb j) at hij
          rw [hjv, ← hm_eq, hswap_aM m hm] at hij
          exact hno_intra m hm hij
        · obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp hB
          change tl.K.Adj (emb i) (emb j) at hij
          rw [hjv, ← hm_eq, hswap_bM m hm] at hij
          exact hno_intra m hm hij.symm
  have hBpos : 1 ≤ Bmin.card := Finset.card_pos.mpr hBmin_ne
  have htree := tree_edgeCard KS hKS_forest (by omega) hKS_conn
  omega

theorem stop_cannot_read_fork (tl : TightLone) {t : Fn} (ht : t ∈ tl.T)
    {a b : Fin tl.N} (hon : t (pr a.val b.val) = true)
    {u : Fn} (hfork : Fork (cone tl.L t) b.val u)
    {hs : Ent} (hstop : Stop (cone tl.L t) a.val b.val hs) (hne_t : hs.1 ≠ t) :
    ¬ Reads hs u := by
  intro rhu
  obtain ⟨Du, sdu, _, fu, _⟩ := hfork
  obtain ⟨Ds, sds, _, bars, hhsK, hop, _, _⟩ := hstop
  have hhsL : hs ∈ tl.L := (cone_mem.mp hhsK).1
  have hbel_u : ∀ z, hs.1 z = true → u z = true := by
    intro z hz
    rw [ent_eq tl.hr.1 hhsL, hop] at hz
    simp only [bop, ite_true, Bool.and_eq_true] at hz
    rcases rhu with h | h
    · exact h ▸ hz.1
    · exact h ▸ hz.2
  have hbel : Below hs.1 t := by
    intro z hsz
    have huz : u z = true := hbel_u z hsz
    have htout : t ∉ Du ∪ Ds := by
      intro hm
      rcases Finset.mem_union.mp hm with h | h
      · exact Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht b).symm.trans (sdu.2 _ h))
      · exact Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht a).symm.trans (sds.2 _ h))
    apply compare_outside (D := Du ∪ Ds) (y := pr a.val b.val) (z := z) _ (cone tl.L t)
      (cone_valid tl.hb.1 t) _ t (term_source (tl.hb.2.1 t ht)) htout hon
    · intro f htr ho hf
      rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
      · exact hf
      · rcases of_decide_eq_true hf with ha' | hb'
        · exact (ho (Finset.mem_union_right _ (ha' ▸ sds.1))).elim
        · exact (ho (Finset.mem_union_left _ (hb' ▸ sdu.1))).elim
    · intro d hd ho
      by_cases hdh : d = hs
      · exact Or.inl (fun _ => hdh ▸ hsz)
      · right
        intro v hv rd _
        rcases Finset.mem_union.mp hv with hvu | hvs
        · have hveq := fu d hd (fun h => ho (Finset.mem_union_left _ h)) v hvu rd
          exact hveq ▸ huz
        · exact (hdh (bars d hd (fun h => ho (Finset.mem_union_right _ h)) v hvs rd)).elim
  have hsink : ∀ v, ¬ Link tl.L hs.1 v :=
    fun _ => safe_sink tl.hb (le_of_eq tl.hLT_eq) tl.hbest (fun z hz => (tl.hb.2.2 z).2 ⟨t, ht, hbel z hz⟩)
  exact hne_t (sink_reach hsink (cone_mem.mp hhsK).2)

theorem pureA_backward_path (tl : TightLone) {w : Fn} (hwV : w ∈ tl.V_verts) (hwP : tl.PureA w)
    {a : Fin tl.N} (hsa : tl.side a = false) (hwa : w (pt a.val) = true) :
    Reaches (tl.L.filter fun e => decide (tl.PureA e.1)) (Proj a.val) w ∧
    EReach tl.E_wires (Proj a.val) w ∧
    ∀ (S : Finset Fn), (∀ p ∈ tl.E_wires, p.1 ∈ S → p.2 ∈ S) → w ∉ S → Proj a.val ∉ S := by
  classical
  let LP := tl.L.filter fun e => decide (tl.PureA e.1)
  have hpath : ∀ n : ℕ, ∀ x : Fn, rank tl.L x = n → x ∈ tl.V_verts → tl.PureA x →
      x (pt a.val) = true → Reaches LP (Proj a.val) x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hrx hxV hxP hxa
      rcases Finset.mem_union.mp hxV with hproj | hgate
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hproj
        have hia : i.val = a.val := of_decide_eq_true hxa
        rw [hia]
      · obtain ⟨e, heL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hgate)
        have heor : e.2.2.2 = false := by
          cases hop : e.2.2.2
          · rfl
          · exact ((tl.no_pure_and_gate heL hop).1 hxP).elim
        rw [ent_eq tl.hr.1 heL, heor] at hxa
        simp only [bop, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hxa
        have hnoB_op (u : Fn) (rdu : Reads e u) : ¬ tl.HasB u := by
          rintro ⟨b, hsb, hub⟩
          have heb : e.1 (pt b.val) = true := by
            rw [ent_eq tl.hr.1 heL, heor]
            rcases rdu with h | h <;> simp [bop, h, hub]
          exact hxP.2 ⟨b, hsb, heb⟩
        obtain ⟨u, rdu, hua⟩ : ∃ u, Reads e u ∧ u (pt a.val) = true := by
          rcases hxa with h | h
          · exact ⟨e.2.1, Or.inl rfl, h⟩
          · exact ⟨e.2.2.1, Or.inr rfl, h⟩
        have huP : tl.PureA u := ⟨⟨a, hsa, hua⟩, hnoB_op u rdu⟩
        have huV : u ∈ tl.V_verts := (tl.A_edges_endpoints (tl.A_edges_mem.mpr ⟨e, heL, rdu, rfl⟩)).1
        have hlt : rank tl.L u < n := hrx ▸ link_rank tl.hr ⟨e, heL, rdu, rfl⟩
        have heLP : e ∈ LP := List.mem_filter.mpr ⟨heL, decide_eq_true hxP⟩
        exact (ih _ hlt u rfl huV huP hua).tail ⟨e, heLP, rdu, rfl⟩
  have hrp : Reaches LP (Proj a.val) w := hpath _ w rfl hwV hwP hwa
  have hstep_E : ∀ u v, Link LP u v → (u, v) ∈ tl.E_wires := by
    intro u v ⟨e, heLP, rdu, hveq⟩
    subst hveq
    obtain ⟨heL, heP⟩ := List.mem_filter.mp heLP
    have heP' : tl.PureA e.1 := of_decide_eq_true heP
    have heor : e.2.2.2 = false := by
      cases hop : e.2.2.2
      · rfl
      · exact ((tl.no_pure_and_gate heL hop).1 heP').elim
    refine Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr ⟨e, heL, rdu, rfl⟩, ?_⟩
    intro hm
    obtain ⟨q, hq, heq⟩ := tl.D_drop_mem.mp hm
    have huq : u = q := (Prod.mk.inj heq).1
    obtain ⟨_, ⟨b, hsb, hub⟩⟩ := tl.q_both (huq ▸ hq)
    have heb : e.1 (pt b.val) = true := by
      rw [ent_eq tl.hr.1 heL, heor]
      rcases rdu with h | h <;> simp [bop, h, hub]
    exact heP'.2 ⟨b, hsb, heb⟩
  have hER : ∀ u v, Reaches LP u v → EReach tl.E_wires u v := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ step ih => exact ih.tail (Or.inl (hstep_E _ _ step))
  have hnotS : ∀ (S : Finset Fn), (∀ p ∈ tl.E_wires, p.1 ∈ S → p.2 ∈ S) →
      ∀ u v, Reaches LP u v → v ∉ S → u ∉ S := by
    intro S hcl u v h
    induction h with
    | refl => exact id
    | tail _ step ih => intro hv hu; exact ih (fun hu' => hv (hcl _ (hstep_E _ _ step) hu')) hu
  exact ⟨hrp, hER _ _ hrp, fun S hcl hwS => hnotS S hcl _ _ hrp hwS⟩

theorem clean_branch_reorder_valid (tl : TightLone) (C_d : Finset Fn)
    (hclosed : ∀ e ∈ tl.L, ∀ u, Reads e u → u ∈ C_d → e.1 ∈ C_d) :
    Valid (tl.L.filter (fun e => decide (e.1 ∈ C_d)) ++ tl.L.filter (fun e => decide (e.1 ∉ C_d))) ∧
    Valid (tl.L.filter (fun e => decide (e.1 ∉ C_d))) := by
  classical
  have go : ∀ K : List Ent, (∀ e ∈ K, e ∈ tl.L) → Valid K →
      Valid (K.filter (fun e => decide (e.1 ∈ C_d)) ++ K.filter (fun e => decide (e.1 ∉ C_d))) ∧
      Valid (K.filter (fun e => decide (e.1 ∉ C_d))) := by
    intro K
    induction K with
    | nil => intro _ _; exact ⟨trivial, trivial⟩
    | cons e K ih =>
      intro hsub hv
      have heL : e ∈ tl.L := hsub e List.mem_cons_self
      obtain ⟨hcat, hout⟩ := ih (fun d hd => hsub d (List.mem_cons_of_mem _ hd)) hv.1
      have hsrc_in_cat (u : Fn) (su : Src K u) :
          Src (K.filter (fun d => decide (d.1 ∈ C_d)) ++ K.filter (fun d => decide (d.1 ∉ C_d))) u := by
        rcases su with h | ⟨d, hd, rfl⟩
        · exact Or.inl h
        · by_cases hdC : d.1 ∈ C_d
          · exact Or.inr ⟨d, List.mem_append_left _ (List.mem_filter.mpr ⟨hd, decide_eq_true hdC⟩), rfl⟩
          · exact Or.inr ⟨d, List.mem_append_right _ (List.mem_filter.mpr ⟨hd, decide_eq_true hdC⟩), rfl⟩
      by_cases heC : e.1 ∈ C_d
      · simp only [List.filter_cons, decide_eq_true heC, decide_eq_false (not_not.mpr heC)]
        exact ⟨⟨hcat, hv.2.1, hsrc_in_cat _ hv.2.2.1, hsrc_in_cat _ hv.2.2.2⟩, hout⟩
      · have hsrc_out (u : Fn) (su : Src K u) (rdu : Reads e u) :
            Src (K.filter (fun d => decide (d.1 ∉ C_d))) u := by
          rcases su with h | ⟨d, hd, rfl⟩
          · exact Or.inl h
          · have hdout : d.1 ∉ C_d := fun hdC => heC (hclosed e heL d.1 rdu hdC)
            exact Or.inr ⟨d, List.mem_filter.mpr ⟨hd, decide_eq_true hdout⟩, rfl⟩
        have hout' : Valid (e :: K.filter (fun d => decide (d.1 ∉ C_d))) :=
          ⟨hout, hv.2.1, hsrc_out _ hv.2.2.1 (Or.inl rfl), hsrc_out _ hv.2.2.2 (Or.inr rfl)⟩
        have hcat' : Valid (K.filter (fun d => decide (d.1 ∈ C_d)) ++
            (e :: K.filter (fun d => decide (d.1 ∉ C_d)))) := by
          have hlift : ∀ A B : List Ent, Valid (A ++ B) →
              Valid (e :: B) → Valid (A ++ (e :: B)) := by
            intro A B
            induction A with
            | nil => intro _ h; exact h
            | cons a A ihA =>
              intro hvAB hveB
              have htail := ihA hvAB.1 hveB
              have hsrc_ins (u : Fn) (su : Src (A ++ B) u) : Src (A ++ (e :: B)) u := by
                rcases su with h | ⟨d, hd, rfl⟩
                · exact Or.inl h
                · rcases List.mem_append.mp hd with hdA | hdB
                  · exact Or.inr ⟨d, List.mem_append_left _ hdA, rfl⟩
                  · exact Or.inr ⟨d, List.mem_append_right _ (List.mem_cons_of_mem _ hdB), rfl⟩
              exact ⟨htail, hvAB.2.1, hsrc_ins _ hvAB.2.2.1, hsrc_ins _ hvAB.2.2.2⟩
          exact hlift _ _ hcat hout'
        simp only [List.filter_cons, decide_eq_false heC, decide_eq_true heC]
        exact ⟨hcat', hout'⟩
  exact go tl.L (fun _ h => h) tl.hr.1

theorem path_exit_inside {K0 : List Ent} {S : Finset Fn} {x y : Fn}
    (hp : Reaches K0 x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ d ∈ K0, d.1 ∉ S ∧ ∃ v ∈ S, Reads d v ∧
      Reaches (K0.filter fun g => decide (g.1 ∈ S)) x v ∧ Reaches K0 d.1 y := by
  classical
  induction hp with
  | refl => exact (hy hx).elim
  | @tail u w hxu step ih =>
    by_cases huS : u ∈ S
    ·
      have go : ∀ a b, Reaches K0 a b → a ∈ S → b ∉ S →
          ∃ d ∈ K0, d.1 ∉ S ∧ ∃ v ∈ S, Reads d v ∧
            Reaches (K0.filter fun g => decide (g.1 ∈ S)) a v ∧ Reaches K0 d.1 b := by
        intro a b hab
        induction hab using Relation.ReflTransGen.head_induction_on with
        | refl => intro ha hb; exact (hb ha).elim
        | @head p q st hqb ih2 =>
          intro hpS hbS
          obtain ⟨d, hd, rdp, rfl⟩ := st
          by_cases hdS : d.1 ∈ S
          · obtain ⟨d', hd', hd'o, v, hvS, rdv, hpv, hd'b⟩ := ih2 hdS hbS
            have hdF : d ∈ K0.filter fun g => decide (g.1 ∈ S) :=
              List.mem_filter.mpr ⟨hd, decide_eq_true hdS⟩
            exact ⟨d', hd', hd'o, v, hvS, rdv, Relation.ReflTransGen.head ⟨d, hdF, rdp, rfl⟩ hpv, hd'b⟩
          · exact ⟨d, hd, hdS, p, hpS, rdp, Relation.ReflTransGen.refl, hqb⟩
      exact go x w (hxu.tail step) hx hy
    · obtain ⟨d, hd, ho, v, hvS, rdv, hpv, hdu⟩ := ih huS
      exact ⟨d, hd, ho, v, hvS, rdv, hpv, hdu.tail step⟩

theorem case2_I_cross_pins_X (tl : TightLone) {w0 : Fn} (hw0V : w0 ∈ tl.V_verts) (hw0P : tl.PureA w0)
    {d : Ent} (hdL : d ∈ tl.L) (hrdw : Reads d w0)
    {C_d : Finset Fn} (hdC : d.1 ∈ C_d) (hw0_notC : w0 ∉ C_d)
    (hE_out : ∀ p ∈ tl.E_wires, p.1 ∈ C_d → p.2 ∈ C_d)
    (hE_in : ∀ p ∈ tl.E_wires, p.2 ∈ C_d → p.1 ∈ C_d ∨ p = (w0, d.1))
    (hcross : ∃ p ∈ tl.D_drop, (p.1 ∈ C_d ∧ p.2 ∉ C_d) ∨ (p.2 ∈ C_d ∧ p.1 ∉ C_d)) :
    ∃ (u : Fn) (hu : u ∈ tl.Q) (t1 : Fn),
      t1 ∈ tl.T ∧ t1 ∈ C_d ∧
      (∀ t ∈ tl.T, Fork (cone tl.L t) (tl.eB hu).2.val u → t ∈ C_d) ∧
      (∀ (u' : Fn) (hu' : u' ∈ tl.Q),
        ((u' ∈ C_d ∧ (tl.c1 hu').1 ∉ C_d) ∨ ((tl.c1 hu').1 ∈ C_d ∧ u' ∉ C_d)) →
        rank tl.L u' ≤ rank tl.L u) ∧
      (u ∉ C_d → ∃ outE ∈ tl.L, Reads outE u ∧ (u, outE.1) ∈ tl.E_wires ∧ Reaches tl.L outE.1 w0) ∧
      (∀ a0 : Fin tl.N, tl.side a0 = false → w0 (pt a0.val) = true →
        tl.K.Adj a0 (tl.eB hu).2 ∧
        ∃ e ∈ tl.M, e.1 = a0 ∧
          (e = tl.eB hu ∨
           (∃ z ∈ tl.Q, z ∈ C_d ∧ rank tl.L u < rank tl.L z ∧ (tl.pick e).1 = .inl z) ∨
           (∃ t ∈ tl.T, t ∈ C_d ∧ (tl.pick e).1 = .inr t))) := by
  classical
  let CrossQ : Finset Fn := tl.Q.filter fun x =>
    ∃ hx : x ∈ tl.Q, (x ∈ C_d ∧ (tl.c1 hx).1 ∉ C_d) ∨ ((tl.c1 hx).1 ∈ C_d ∧ x ∉ C_d)
  have hCrossQ_ne : CrossQ.Nonempty := by
    obtain ⟨p, hpD, hpc⟩ := hcross
    obtain ⟨x, hx, rfl⟩ := tl.D_drop_mem.mp hpD
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hx, hpc⟩⟩
  obtain ⟨u, hu_cr, hu_max⟩ := CrossQ.exists_max_image (rank tl.L) hCrossQ_ne
  obtain ⟨hu, _, hu_orient⟩ := Finset.mem_filter.mp hu_cr
  have hmax : ∀ (u' : Fn) (hu' : u' ∈ tl.Q),
      ((u' ∈ C_d ∧ (tl.c1 hu').1 ∉ C_d) ∨ ((tl.c1 hu').1 ∈ C_d ∧ u' ∉ C_d)) →
      rank tl.L u' ≤ rank tl.L u := fun u' hu' hc =>
    hu_max u' (Finset.mem_filter.mpr ⟨hu', hu', hc⟩)
  have hA_out : ∀ x y, Link tl.L x y → rank tl.L u < rank tl.L x → x ∈ C_d → y ∈ C_d := by
    intro x y hxy hrx hxC
    by_cases hD : (x, y) ∈ tl.D_drop
    · obtain ⟨x', hx', heq⟩ := tl.D_drop_mem.mp hD
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      by_contra hyC
      have := hmax x hx' (Or.inl ⟨hxC, hyC⟩)
      omega
    · exact hE_out (x, y) (Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr hxy, hD⟩) hxC
  have hA_in : ∀ x y, Link tl.L x y → rank tl.L u < rank tl.L x → y ∈ C_d → x ∉ C_d →
      x = w0 ∧ y = d.1 := by
    intro x y hxy hrx hyC hxC
    by_cases hD : (x, y) ∈ tl.D_drop
    · obtain ⟨x', hx', heq⟩ := tl.D_drop_mem.mp hD
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have := hmax x hx' (Or.inr ⟨hyC, hxC⟩)
      omega
    · have hE := Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr hxy, hD⟩
      rcases hE_in (x, y) hE hyC with h | h
      · exact (hxC h).elim
      · exact Prod.mk.inj h
  have hreach_stay : ∀ x y, Reaches tl.L x y → rank tl.L u < rank tl.L x → x ∈ C_d → y ∈ C_d := by
    intro x y hp hrx hxC
    induction hp with
    | refl => exact hxC
    | tail hxz step ih =>
      exact hA_out _ _ step (lt_of_lt_of_le hrx (reach_rank tl.hr hxz)) ih
  have hrec := tl.c1_c2_reconv hu
  have hc2_E : (u, (tl.c2 hu).1) ∈ tl.E_wires := by
    refine Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr ⟨tl.c2 hu, hrec.2.1, hrec.2.2.2.2.1, rfl⟩, ?_⟩
    intro hm
    obtain ⟨w, hw, heq⟩ := tl.D_drop_mem.mp hm
    obtain ⟨rfl, eq2⟩ := Prod.mk.inj heq
    exact hrec.2.2.1 (output_unique tl.hr hrec.1 hrec.2.1 eq2.symm)
  have hu_ne_w0 : u ≠ w0 := fun eq => hw0P.2 (eq ▸ (tl.q_both hu).2)
  obtain ⟨inE, outE, hor_io, hinC, houtC⟩ :
      ∃ inE outE : Ent,
        ((inE = tl.c1 hu ∧ outE = tl.c2 hu) ∨ (inE = tl.c2 hu ∧ outE = tl.c1 hu)) ∧
        inE.1 ∈ C_d ∧ outE.1 ∉ C_d := by
    rcases hu_orient with ⟨huC, hc1o⟩ | ⟨hc1C, huo⟩
    · exact ⟨tl.c2 hu, tl.c1 hu, Or.inr ⟨rfl, rfl⟩, hE_out _ hc2_E huC, hc1o⟩
    · have hc2o : (tl.c2 hu).1 ∉ C_d := by
        intro hc2C
        rcases hE_in _ hc2_E hc2C with h | h
        · exact huo h
        · exact hu_ne_w0 (Prod.mk.inj h).1
      exact ⟨tl.c1 hu, tl.c2 hu, Or.inl ⟨rfl, rfl⟩, hc1C, hc2o⟩
  have hinL : inE ∈ tl.L := hor_io.elim (fun h => h.1 ▸ hrec.1) (fun h => h.1 ▸ hrec.2.1)
  have houtL : outE ∈ tl.L := hor_io.elim (fun h => h.2 ▸ hrec.2.1) (fun h => h.2 ▸ hrec.1)
  have hin_rd : Reads inE u := hor_io.elim (fun h => h.1 ▸ hrec.2.2.2.1) (fun h => h.1 ▸ hrec.2.2.2.2.1)
  have hout_rd : Reads outE u := hor_io.elim (fun h => h.2 ▸ hrec.2.2.2.2.1) (fun h => h.2 ▸ hrec.2.2.2.1)
  have hio_ne : inE ≠ outE := hor_io.elim (fun h => h.1 ▸ h.2 ▸ hrec.2.2.1) (fun h => h.1 ▸ h.2 ▸ hrec.2.2.1.symm)
  have hr_in : rank tl.L u < rank tl.L inE.1 := link_rank tl.hr ⟨inE, hinL, hin_rd, rfl⟩
  have hr_out : rank tl.L u < rank tl.L outE.1 := link_rank tl.hr ⟨outE, houtL, hout_rd, rfl⟩
  obtain ⟨t1, ht1, hon1, hfork1⟩ := tl.eB_charge hu
  let a1 := (tl.eB hu).1
  let b1 := (tl.eB hu).2
  have hok1 := tl.hMok _ (tl.eB_mem hu)
  have hc_in_t1 := tl.cone_readers_of_Q hu hfork1
  have hinK : inE ∈ cone tl.L t1 := hor_io.elim (fun h => h.1 ▸ hc_in_t1.1) (fun h => h.1 ▸ hc_in_t1.2.1)
  have houtK : outE ∈ cone tl.L t1 := hor_io.elim (fun h => h.2 ▸ hc_in_t1.2.1) (fun h => h.2 ▸ hc_in_t1.1)
  have ht1C : t1 ∈ C_d := hreach_stay inE.1 t1 (cone_mem.mp hinK).2 hr_in hinC
  have hcross_entry : ∀ x y, Reaches tl.L x y → rank tl.L u < rank tl.L x → x ∉ C_d → y ∈ C_d →
      Reaches tl.L x w0 ∧ Reaches tl.L d.1 y := by
    intro x y hp hrx hxo hyC
    induction hp with
    | refl => exact (hxo hyC).elim
    | @tail p q hxp step ih =>
      by_cases hpC : p ∈ C_d
      · obtain ⟨h1, h2⟩ := ih hpC
        exact ⟨h1, h2.tail step⟩
      · have hre := hA_in p q step (lt_of_lt_of_le hrx (reach_rank tl.hr hxp)) hyC hpC
        exact ⟨hre.1 ▸ hxp, hre.2 ▸ Relation.ReflTransGen.refl⟩
  obtain ⟨hout_to_w0, hd_to_t1⟩ := hcross_entry outE.1 t1 (cone_mem.mp houtK).2 hr_out houtC ht1C
  have hr_w0 : rank tl.L u < rank tl.L w0 := lt_of_lt_of_le hr_out (reach_rank tl.hr hout_to_w0)
  obtain ⟨gw, hgwL, hgw_eq⟩ : ∃ gw ∈ tl.L, gw.1 = w0 := by
    rcases Finset.mem_union.mp hw0V with hproj | hgate
    · exfalso
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hproj
      rcases Relation.ReflTransGen.cases_tail hout_to_w0 with heq | ⟨p, _, ⟨g, hgL, _, hgeq⟩⟩
      · exact tl.hr.2.1 outE houtL (Or.inr ⟨i.val, heq.symm⟩)
      · exact tl.hr.2.1 g hgL (Or.inr ⟨i.val, hgeq⟩)
    · exact List.mem_map.mp (List.mem_toFinset.mp hgate)
  have hgw_or : gw.2.2.2 = false := by
    cases hop : gw.2.2.2
    · rfl
    · exact ((tl.no_pure_and_gate hgwL hop).1 (hgw_eq.symm ▸ hw0P)).elim
  have hout_ne_gw : outE ≠ gw := by
    intro eq
    have hwb : w0 (pt b1.val) = true := by
      rw [← hgw_eq, ent_eq tl.hr.1 hgwL, hgw_or]
      have hfu : u (pt b1.val) = true := fork_hot hfork1
      rcases (eq ▸ hout_rd) with h | h <;> simp [bop, h, hfu]
    exact hw0P.2 ⟨b1, hok1.2.1, hwb⟩
  have hLgw_stay_out : ∀ x y, Reaches (tl.L.filter fun g => decide (g ≠ gw)) x y →
      rank tl.L u < rank tl.L x → x ∉ C_d → x ≠ w0 → y ∉ C_d ∧ y ≠ w0 := by
    intro x y hp hrx hxo hxw
    induction hp with
    | refl => exact ⟨hxo, hxw⟩
    | @tail p q hxp step ih =>
      obtain ⟨g, hgF, rdp, rfl⟩ := step
      obtain ⟨hgL, hgne⟩ := List.mem_filter.mp hgF
      have hne_gw : g ≠ gw := of_decide_eq_true hgne
      have hgw' : g.1 ≠ w0 := fun eq => hne_gw (output_unique tl.hr hgL hgwL (eq.trans hgw_eq.symm))
      refine ⟨fun hgC => ?_, hgw'⟩
      have hpx := hA_in p g.1 ⟨g, hgL, rdp, rfl⟩
        (lt_of_lt_of_le hrx (reach_rank tl.hr (reaches_mono (fun a ha => (List.mem_filter.mp ha).1) hxp)))
        hgC ih.1
      exact ih.2 hpx.1
  have hw0_on_1 : w0 (pr a1.val b1.val) = true := by
    cases h : w0 (pr a1.val b1.val)
    · exfalso
      obtain ⟨_, _, x, p1, p2⟩ := tl.dead_gate_still_reconv_B hu ht1 hon1 hfork1 hgwL (hgw_eq.symm ▸ h)
      have h1 : Reaches (tl.L.filter fun g => decide (g ≠ gw)) inE.1 x ∧
                Reaches (tl.L.filter fun g => decide (g ≠ gw)) outE.1 x := by
        rcases hor_io with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨p1, p2⟩
        · exact ⟨p2, p1⟩
      have hxC : x ∈ C_d :=
        hreach_stay inE.1 x (reaches_mono (fun a ha => (List.mem_filter.mp ha).1) h1.1) hr_in hinC
      have hout_ne_w0 : outE.1 ≠ w0 := fun eq => hout_ne_gw (output_unique tl.hr houtL hgwL (eq.trans hgw_eq.symm))
      exact (hLgw_stay_out outE.1 x h1.2 hr_out houtC hout_ne_w0).1 hxC
    · rfl
  obtain ⟨hs1, hstop1, hne_t1⟩ := tl.eB_stop hu ht1 hon1
  have ht1_on_X : ∀ a0 : Fin tl.N, tl.side a0 = false → w0 (pt a0.val) = true →
      t1 (pr a0.val b1.val) = true := by
    intro a0 hsa0 hw0a0
    obtain ⟨Ds1, sds1, _, bars1, hhs1K, hop1, offA1, offB1, u1s, v1s, ru1s, rv1s, hu1a, hv1b, hne_uv1⟩ := hstop1
    have hhs1L : hs1 ∈ tl.L := (cone_mem.mp hhs1K).1
    have hhs1_ne_gw : hs1 ≠ gw := fun eq => by rw [eq, hgw_or] at hop1; contradiction
    have hhs1_ne_w0 : hs1.1 ≠ w0 := fun eq => hhs1_ne_gw (output_unique tl.hr hhs1L hgwL (eq.trans hgw_eq.symm))
    have hw0_K1 : w0 ∈ (cone tl.L t1).map Prod.fst :=
      List.mem_map.mpr ⟨gw, cone_mem.mpr ⟨hgwL, hgw_eq.symm ▸ (Relation.ReflTransGen.single ⟨d, hdL, hrdw, rfl⟩).trans hd_to_t1⟩, hgw_eq⟩
    have hgwK1 : gw ∈ cone tl.L t1 :=
      cone_mem.mpr ⟨hgwL, hgw_eq.symm ▸ (Relation.ReflTransGen.single ⟨d, hdL, hrdw, rfl⟩).trans hd_to_t1⟩
    cases hw0a1 : w0 (pt a1.val)
    case false =>
      have hw0_b1 : w0 (pt b1.val) = false := by
        cases h : w0 (pt b1.val)
        · rfl
        · exact (hw0P.2 ⟨b1, hok1.2.1, h⟩).elim
      have ha1_to_w0 : Reaches (cone tl.L t1) (Proj a1.val) w0 := by
        have hsrcw : Src (cone tl.L t1) w0 := Or.inr ⟨gw, hgwK1, hgw_eq⟩
        exact reaches_input (cone_valid tl.hb.1 t1) hsrcw (pair_away a1.val b1.val) (by rw [hw0_b1, hw0_on_1]; decide)
      have hw0_notD1 : w0 ∉ Ds1 := fun h => Bool.false_ne_true (hw0a1.symm.trans (sds1.2 _ h))
      obtain ⟨g1, hg1K, hg1o, v1, hv1D, rdv1, _, hg1_w0⟩ := path_exit_inside ha1_to_w0 sds1.1 hw0_notD1
      have hg1_eq : g1 = hs1 := bars1 g1 hg1K hg1o v1 hv1D rdv1
      have hhs1_w0 : Reaches tl.L hs1.1 w0 := hg1_eq ▸ reaches_mono (fun x hx => (cone_mem.mp hx).1) hg1_w0
      have hr_hs1 : rank tl.L u < rank tl.L hs1.1 := by
        obtain ⟨Du1, sdu1, _, fu1, _⟩ := hfork1
        have hv1_src : Src (cone tl.L t1) v1s := source_operand (cone_valid tl.hb.1 t1) hhs1K rv1s
        have hv1_ne1 : v1s ≠ fun _ => true := by
          rcases rv1s with rfl | rfl
          · exact (red_no_const tl.hr hs1 hhs1L true).1
          · exact (red_no_const tl.hr hs1 hhs1L true).2
        have hpb_hs : Reaches (cone tl.L t1) (Proj b1.val) hs1.1 :=
          (reaches_of_hot_in_cone tl.hr.1 hv1_src hv1_ne1 hv1b).tail ⟨hs1, hhs1K, rv1s, rfl⟩
        have hhs1_notDu : hs1.1 ∉ Du1 := fun h => Bool.false_ne_true (offB1.symm.trans (sdu1.2 _ h))
        obtain ⟨g2, hg2K, hg2o, v2, hv2D, rdv2, _, hg2_hs⟩ := path_exit_inside hpb_hs sdu1.1 hhs1_notDu
        have hv2u := fu1 g2 hg2K hg2o v2 hv2D rdv2
        exact lt_of_lt_of_le (link_rank tl.hr ⟨g2, (cone_mem.mp hg2K).1, hv2u ▸ rdv2, rfl⟩)
          (reach_rank tl.hr (reaches_mono (fun x hx => (cone_mem.mp hx).1) hg2_hs))
      have hhs1_notC : hs1.1 ∉ C_d := fun hC => hw0_notC (hreach_stay hs1.1 w0 hhs1_w0 hr_hs1 hC)
      let Lgw := tl.L.filter fun g => decide (g ≠ gw)
      let Rhs : Finset Fn := ((cone tl.L t1).map Prod.fst).toFinset.filter fun w => Reaches Lgw hs1.1 w
      let Dbig : Finset Fn := Ds1 ∪ Rhs
      have ht1_outB : t1 ∉ Dbig := by
        intro hm
        rcases Finset.mem_union.mp hm with h | h
        · exact Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht1 a1).symm.trans (sds1.2 _ h))
        · exact (hLgw_stay_out hs1.1 t1 (Finset.mem_filter.mp h).2 hr_hs1 hhs1_notC hhs1_ne_w0).1 ht1C
      apply compare_outside (D := Dbig) (y := pr a1.val b1.val) (z := pr a0.val b1.val) _
        (cone tl.L t1) (cone_valid tl.hb.1 t1) _ t1 (term_source (tl.hb.2.1 t1 ht1)) ht1_outB hon1
      · intro f htr ho hf
        rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
        · exact hf
        · rcases of_decide_eq_true hf with ha' | hb'
          · exact (ho (Finset.mem_union_left _ (ha' ▸ sds1.1))).elim
          · exact decide_eq_true (Or.inr hb')
      · intro g hg ho
        by_cases hgg : g = gw
        · exact Or.inl (fun _ => hgg ▸ hgw_eq.symm ▸ pair_mono_left (src_mono tl.hr.1 (tl.V_verts_src hw0V)) a0.val b1.val hw0a0)
        · right
          intro v hv rd _
          exfalso
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · have hge := bars1 g hg (fun h => ho (Finset.mem_union_left _ h)) v hv1 rd
            apply ho; apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, rfl⟩), hge ▸ Relation.ReflTransGen.refl⟩
          · have hrg : Reaches Lgw hs1.1 g.1 :=
              (Finset.mem_filter.mp hv2).2.tail ⟨g, List.mem_filter.mpr ⟨(cone_mem.mp hg).1, decide_eq_true hgg⟩, rd, rfl⟩
            apply ho; apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, rfl⟩), hrg⟩
    case true =>
      have hw0_inD1 : w0 ∈ Ds1 := by
        by_contra hwo
        have awayA : Away a1.val (fun _ => false) (pt a1.val) := fun i hi => by simp [pt, hi]
        have hhz : hs1.1 (fun _ => false) = false := by
          cases hh : hs1.1 (fun _ => false)
          · rfl
          · have := mono_ent (cone_valid tl.hb.1 t1) hhs1K _ (pt a1.val) (by simp) hh
            simp [a1, offA1] at this
        have hcut := cut_agree (cone_valid (cone_valid tl.hb.1 t1) w0) sds1.1 awayA (fun g hg ho v hv rd => by
          rw [bars1 g (cone_mem.mp hg).1 ho v hv rd, hhz, offA1])
          w0 (term_source (Or.inr ⟨gw, hgwK1, hgw_eq⟩)) hwo
        rw [tl.V_verts_zero_false hw0V, hw0a1] at hcut
        contradiction
      have hw0_to_t1 : Reaches (cone tl.L t1) w0 t1 :=
        reaches_in_cone ((Relation.ReflTransGen.single ⟨d, hdL, hrdw, rfl⟩).trans hd_to_t1) Relation.ReflTransGen.refl
      have ht1_notD1 : t1 ∉ Ds1 := fun h =>
        Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht1 a1).symm.trans (sds1.2 _ h))
      obtain ⟨g1, hg1K, hg1o, xs, hxsD, rdxs, hpath_xs, _⟩ := path_exit_inside hw0_to_t1 hw0_inD1 ht1_notD1
      have hg1_eq : g1 = hs1 := bars1 g1 hg1K hg1o xs hxsD rdxs
      subst g1
      have hhs1_on : ∀ ax : Fin tl.N, xs (pt ax.val) = true → hs1.1 (pr ax.val b1.val) = true := by
        intro ax hxs_ax
        have hxs_ne_v1s : xs ≠ v1s := by
          intro eq
          have hx_a1 : v1s (pt a1.val) = true := eq ▸ sds1.2 xs hxsD
          have h1 := and_operands tl.hr.1 hhs1L hop1 ru1s rv1s hne_uv1
          have h2 : hs1.1 (pt a1.val) = true := by
            have hu1a' : u1s (pt a1.val) = true := hu1a
            simp only [h1, hu1a', hx_a1, Bool.and_self]
          exact Bool.false_ne_true (offA1.symm.trans h2)
        have hxs_eq_u1 : xs = u1s := by
          rcases rdxs with h | h <;> rcases ru1s with hA | hA <;> rcases rv1s with hB | hB
          · exact h.symm.trans hA
          · exact h.symm.trans hA
          · exact (hxs_ne_v1s (h.symm.trans hB)).elim
          · exact (hne_uv1 (hA.symm.trans hB)).elim
          · exact (hne_uv1 (hA.symm.trans hB)).elim
          · exact (hxs_ne_v1s (h.symm.trans hB)).elim
          · exact h.symm.trans hA
          · exact h.symm.trans hA
        have h1 := and_operands tl.hr.1 hhs1L hop1 ru1s rv1s hne_uv1
        have mu1 := src_mono tl.hr.1 (source_operand tl.hr.1 hhs1L ru1s)
        have mv1 := src_mono tl.hr.1 (source_operand tl.hr.1 hhs1L rv1s)
        simp only [h1, pair_mono_left mu1 ax.val b1.val (hxs_eq_u1 ▸ hxs_ax),
          pair_mono_right mv1 ax.val b1.val hv1b, Bool.and_self]
      have hbel_xs : Below w0 xs := by
        have go : ∀ z, Reaches ((cone tl.L t1).filter fun g => decide (g.1 ∈ Ds1)) z xs → Below z xs := by
          intro z hp
          induction hp using Relation.ReflTransGen.head_induction_on with
          | refl => exact fun _ h => h
          | @head p q st _ ih =>
            obtain ⟨g, hgF, rdp, rfl⟩ := st
            obtain ⟨hgK, hgDs⟩ := List.mem_filter.mp hgF
            have hgDs' : g.1 ∈ Ds1 := of_decide_eq_true hgDs
            have hgL : g ∈ tl.L := (cone_mem.mp hgK).1
            cases hopg : g.2.2.2
            · intro y hpy
              apply ih y
              rw [ent_eq tl.hr.1 hgL, hopg]
              rcases rdp with h | h <;> simp [bop, h, hpy]
            · exfalso
              obtain ⟨wand, hwandQ, hfork_w, hbel_w⟩ := tl.noncold_and_below hgL hopg (sds1.2 g.1 hgDs')
              have hbel_w_xs : Below wand xs := fun y hy => ih y (hbel_w y hy)
              have hokw := tl.hMok _ (tl.eA_mem hwandQ)
              have hne_ew : tl.eA hwandQ ≠ tl.eB hu := by
                intro eq; have := congrArg tl.pick eq; rw [tl.eA_pick hwandQ, tl.eB_pick hu] at this; simp at this
              have hap := tl.hMap _ (tl.eA_mem hwandQ) _ (tl.eB_mem hu) hne_ew
              obtain ⟨tw, htw, onw, forkw⟩ := tl.eA_charge hwandQ
              have hadj1 : tl.K.Adj a1 (tl.eA hwandQ).2 :=
                bip_term_edge tl.hb tl.hptf htw (by rw [hok1.1, hokw.2.1]; decide)
                  (fork_transfer (cone_valid tl.hb.1 tw) (term_source (tl.hb.2.1 tw htw))
                    (bip_term_off tl.hb tl.hptf htw (tl.eA hwandQ).1) onw forkw (fork_hot hfork_w))
              have hxs_aw : xs (pt (tl.eA hwandQ).1.val) = true := hbel_w_xs _ (fork_hot forkw)
              have hhs1_awb1 : hs1.1 (pr (tl.eA hwandQ).1.val b1.val) = true := hhs1_on _ hxs_aw
              have hadj2 : tl.K.Adj (tl.eA hwandQ).1 b1 := by
                apply bip_term_edge tl.hb tl.hptf ht1 (by rw [hokw.1, hok1.2.1]; decide)
                apply compare_outside (D := Ds1) (y := pr a1.val b1.val) (z := pr (tl.eA hwandQ).1.val b1.val) _
                  (cone tl.L t1) (cone_valid tl.hb.1 t1) _ t1 (term_source (tl.hb.2.1 t1 ht1)) ht1_notD1 hon1
                · intro f htr ho hf
                  rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
                  · exact hf
                  · rcases of_decide_eq_true hf with ha' | hb'
                    · exact (ho (ha' ▸ sds1.1)).elim
                    · exact decide_eq_true (Or.inr hb')
                · intro d0 hd0 ho
                  by_cases hd0h : d0 = hs1
                  · exact Or.inl (fun _ => hd0h ▸ hhs1_awb1)
                  · right; intro v hv rd _; exact (hd0h (bars1 d0 hd0 ho v hv rd)).elim
              exact cross_cycle tl.hf hap hokw.2.2 hok1.2.2 hadj1 hadj2
        exact go w0 hpath_xs
      have hhs1_a0b1 : hs1.1 (pr a0.val b1.val) = true := hhs1_on a0 (hbel_xs _ hw0a0)
      apply compare_outside (D := Ds1) (y := pr a1.val b1.val) (z := pr a0.val b1.val) _
        (cone tl.L t1) (cone_valid tl.hb.1 t1) _ t1 (term_source (tl.hb.2.1 t1 ht1)) ht1_notD1 hon1
      · intro f htr ho hf
        rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
        · exact hf
        · rcases of_decide_eq_true hf with ha' | hb'
          · exact (ho (ha' ▸ sds1.1)).elim
          · exact decide_eq_true (Or.inr hb')
      · intro d0 hd0 ho
        by_cases hd0h : d0 = hs1
        · exact Or.inl (fun _ => hd0h ▸ hhs1_a0b1)
        · right; intro v hv rd _; exact (hd0h (bars1 d0 hd0 ho v hv rd)).elim
  have hall_tB : ∀ t ∈ tl.T, Fork (cone tl.L t) (tl.eB hu).2.val u → t ∈ C_d := by
    intro t _ hft
    have hct := tl.cone_readers_of_Q hu hft
    have hinKt : inE ∈ cone tl.L t := hor_io.elim (fun h => h.1 ▸ hct.1) (fun h => h.1 ▸ hct.2.1)
    exact hreach_stay inE.1 t (cone_mem.mp hinKt).2 hr_in hinC
  refine ⟨u, hu, t1, ht1, ht1C, hall_tB, hmax, ?_, ?_⟩
  · intro huo
    rcases hor_io with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨tl.c2 hu, hrec.2.1, hrec.2.2.2.2.1, hc2_E, hout_to_w0⟩
    · exfalso
      rcases hu_orient with ⟨huC, _⟩ | ⟨hc1C, _⟩
      · exact huo huC
      · exact houtC hc1C
  · intro a0 hsa0 hw0a0
    have hon0 : t1 (pr a0.val b1.val) = true := ht1_on_X a0 hsa0 hw0a0
    have hadj0 : tl.K.Adj a0 b1 := bip_term_edge tl.hb tl.hptf ht1 (by rw [hsa0, hok1.2.1]; decide) hon0
    refine ⟨hadj0, ?_⟩
    by_cases ha01 : a0 = a1
    · exact ⟨tl.eB hu, tl.eB_mem hu, ha01.symm, Or.inl rfl⟩
    have hK1 := cone_valid tl.hb.1 t1
    have hwalk0 := cone_walk hK1 (term_source (tl.hb.2.1 t1 ht1))
      (bip_term_off tl.hb tl.hptf ht1 a0) (bip_term_off tl.hb tl.hptf ht1 b1) hon0
    have hgwK1 : gw ∈ cone tl.L t1 :=
      cone_mem.mpr ⟨hgwL, hgw_eq.symm ▸ (Relation.ReflTransGen.single ⟨d, hdL, hrdw, rfl⟩).trans hd_to_t1⟩
    have hw0_to_t1 : Reaches (cone tl.L t1) w0 t1 :=
      reaches_in_cone ((Relation.ReflTransGen.single ⟨d, hdL, hrdw, rfl⟩).trans hd_to_t1) Relation.ReflTransGen.refl
    have hpure_a0 := (tl.pureA_backward_path hw0V hw0P hsa0 hw0a0).1
    rcases hwalk0 with ⟨z0, hfork0⟩ | ⟨hs0, hstop0⟩
    ·
      have hz0Q : z0 ∈ tl.Q := (tl.hQ z0).mpr (fork_credit hfork0)
      have ⟨Dz0, sdz0, _, fz0, _⟩ := hfork0
      have hw0_inDz0 : w0 ∈ Dz0 := by
        by_contra hwo
        have hpathP : Reaches (tl.L.filter fun e => decide (tl.PureA e.1)) (Proj a0.val) w0 := hpure_a0
        obtain ⟨g, hgF, hgo, v, hvD, rdv, _, hgw⟩ := path_exit_inside hpathP sdz0.1 hwo
        have hgK : g ∈ cone tl.L t1 :=
          cone_mem.mpr ⟨(List.mem_filter.mp hgF).1,
            (reaches_mono (fun x hx => (List.mem_filter.mp hx).1) hgw).trans
              ((Relation.ReflTransGen.single ⟨d, hdL, hrdw, rfl⟩).trans hd_to_t1)⟩
        have hvz := fz0 g hgK hgo v hvD rdv
        have hv_noB : ¬ tl.HasB v := by
          obtain ⟨hgL, hgP⟩ := List.mem_filter.mp hgF
          have hgP' : tl.PureA g.1 := of_decide_eq_true hgP
          have hgor : g.2.2.2 = false := by
            cases hop : g.2.2.2
            · rfl
            · exact ((tl.no_pure_and_gate hgL hop).1 hgP').elim
          rintro ⟨b, hsb, hvb⟩
          have hgb : g.1 (pt b.val) = true := by
            rw [ent_eq tl.hr.1 hgL, hgor]; rcases rdv with h | h <;> simp [bop, h, hvb]
          exact hgP'.2 ⟨b, hsb, hgb⟩
        exact hv_noB (hvz ▸ (tl.q_both hz0Q).2)
      have ht1_notDz0 : t1 ∉ Dz0 := fun h =>
        Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht1 a0).symm.trans (sdz0.2 _ h))
      obtain ⟨g, hgK, hgo, v, hvD, rdv, hp_wv, _⟩ := path_exit_inside hw0_to_t1 hw0_inDz0 ht1_notDz0
      have hvz := fz0 g hgK hgo v hvD rdv
      subst hvz
      have hv_ne_w0 : v ≠ w0 := fun eq => hw0P.2 (eq ▸ (tl.q_both hz0Q).2)
      have hv_ge_d : Reaches tl.L d.1 v := by
        have hv_from_w0 : Reaches tl.L w0 v :=
          reaches_mono (fun x hx => (cone_mem.mp (List.mem_filter.mp hx).1).1) hp_wv
        rcases Relation.ReflTransGen.cases_head hv_from_w0 with h | ⟨x, hx1, hx2⟩
        · exact (hv_ne_w0 h.symm).elim
        ·
          exact (by
            have hd_inDz0 : d.1 ∈ Dz0 := by
              by_contra hdo
              have hdK : d ∈ cone tl.L t1 := cone_mem.mpr ⟨hdL, hd_to_t1⟩
              exact hv_ne_w0 (fz0 d hdK hdo w0 hw0_inDz0 hrdw).symm
            have hd_to_t1_K : Reaches (cone tl.L t1) d.1 t1 := reaches_in_cone hd_to_t1 Relation.ReflTransGen.refl
            obtain ⟨g', hg'K, hg'o, v', hv'D, rdv', hdv', _⟩ := path_exit_inside hd_to_t1_K hd_inDz0 ht1_notDz0
            have hv'eq := fz0 g' hg'K hg'o v' hv'D rdv'
            rw [← hv'eq]
            exact reaches_mono (fun y hy => (cone_mem.mp (List.mem_filter.mp hy).1).1) hdv')
      have hr_d : rank tl.L u < rank tl.L d.1 := hr_w0.trans (link_rank tl.hr ⟨d, hdL, hrdw, rfl⟩)
      have hvC : v ∈ C_d := hreach_stay d.1 v hv_ge_d hr_d hdC
      have hrv_gt : rank tl.L u < rank tl.L v := lt_of_lt_of_le hr_d (reach_rank tl.hr hv_ge_d)
      have hch0 : BipCharge tl.L tl.T (a0, b1) (.inl v, false) := ⟨t1, ht1, hon0, hfork0⟩
      have hne_ea_eb : tl.eA hz0Q ≠ tl.eB hu := by
        intro eq; have := congrArg tl.pick eq; rw [tl.eA_pick hz0Q, tl.eB_pick hu] at this; simp at this
      have hap_b1 : b1 ≠ (tl.eA hz0Q).2 := (tl.hMap _ (tl.eB_mem hu) _ (tl.eA_mem hz0Q) hne_ea_eb.symm).2.2.2
      have hok_ea := tl.hMok _ (tl.eA_mem hz0Q)
      have hnot_ap : ¬ Apart (a0, b1) (tl.eA hz0Q) := fun hap =>
        bip_different_charges (p := (a0, b1)) tl.hf tl.hr tl.hb tl.hptf hsa0 hok1.2.1 hadj0
          hok_ea.1 hok_ea.2.1 hok_ea.2.2 hap _ hch0 (tl.eA_pick hz0Q ▸ tl.pick_spec (tl.eA_mem hz0Q))
      have ha0_eq : (tl.eA hz0Q).1 = a0 := by
        by_contra hne
        apply hnot_ap
        refine ⟨Ne.symm hne, ?_, ?_, hap_b1⟩
        · intro eq; change a0 = _ at eq; rw [eq, hok_ea.2.1] at hsa0; exact Bool.false_ne_true hsa0.symm
        · intro eq; change b1 = _ at eq; have hsb : tl.side b1 = true := hok1.2.1
          rw [eq, hok_ea.1] at hsb; exact Bool.false_ne_true hsb
      exact ⟨tl.eA hz0Q, tl.eA_mem hz0Q, ha0_eq, Or.inr (Or.inl ⟨v, hz0Q, hvC, hrv_gt, by rw [tl.eA_pick hz0Q]⟩)⟩
    ·
      have ⟨Ds0, sds0, hhs0_outD0, bars0, hhs0K, hop0, offA0, offB0, x0s, y0s, rx0s, ry0s, hx0a, hy0b, hne_xy0⟩ := hstop0
      have hhs0L : hs0 ∈ tl.L := (cone_mem.mp hhs0K).1
      by_cases hhs0_t1 : hs0.1 = t1
      ·
        have hhs0_ops : (hs0.2.1 (pt a0.val) = true ∧ hs0.2.2.1 (pt b1.val) = true) ∨
                        (hs0.2.1 (pt b1.val) = true ∧ hs0.2.2.1 (pt a0.val) = true) := by
          rcases rx0s with hA | hA <;> rcases ry0s with hB | hB
          · exact (hne_xy0 (hA.symm.trans hB)).elim
          · exact Or.inl ⟨hA.symm ▸ hx0a, hB.symm ▸ hy0b⟩
          · exact Or.inr ⟨hB.symm ▸ hy0b, hA.symm ▸ hx0a⟩
          · exact (hne_xy0 (hA.symm.trans hB)).elim
        rcases hhs0_ops with ⟨h1a, h2b⟩ | ⟨h1b, h2a⟩
        · have hch0 : BipCharge tl.L tl.T (a0, b1) (.inr t1, false) := ⟨ht1, hs0, hhs0L, hhs0_t1, hop0, h1a, h2b⟩
          have hne_e : tl.eT1 ht1 ≠ tl.eB hu := by
            intro eq; have := congrArg tl.pick eq; rw [tl.eT1_pick ht1, tl.eB_pick hu] at this; simp at this
          have hap_b1 : b1 ≠ (tl.eT1 ht1).2 := (tl.hMap _ (tl.eB_mem hu) _ (tl.eT1_mem ht1) hne_e.symm).2.2.2
          have hok_e := tl.hMok _ (tl.eT1_mem ht1)
          have hnot_ap : ¬ Apart (a0, b1) (tl.eT1 ht1) := fun hap =>
            bip_different_charges (p := (a0, b1)) tl.hf tl.hr tl.hb tl.hptf hsa0 hok1.2.1 hadj0
              hok_e.1 hok_e.2.1 hok_e.2.2 hap _ hch0 (tl.eT1_pick ht1 ▸ tl.pick_spec (tl.eT1_mem ht1))
          have ha0_eq : (tl.eT1 ht1).1 = a0 := by
            by_contra hne
            apply hnot_ap
            refine ⟨Ne.symm hne, ?_, ?_, hap_b1⟩
            · intro eq; change a0 = _ at eq; rw [eq, hok_e.2.1] at hsa0; exact Bool.false_ne_true hsa0.symm
            · intro eq; change b1 = _ at eq; have hsb : tl.side b1 = true := hok1.2.1
              rw [eq, hok_e.1] at hsb; exact Bool.false_ne_true hsb
          exact ⟨tl.eT1 ht1, tl.eT1_mem ht1, ha0_eq, Or.inr (Or.inr ⟨t1, ht1, ht1C, by rw [tl.eT1_pick ht1]⟩)⟩
        · have hch0 : BipCharge tl.L tl.T (a0, b1) (.inr t1, true) := ⟨ht1, hs0, hhs0L, hhs0_t1, hop0, h1b, h2a⟩
          have hne_e : tl.eT2 ht1 ≠ tl.eB hu := by
            intro eq; have := congrArg tl.pick eq; rw [tl.eT2_pick ht1, tl.eB_pick hu] at this; simp at this
          have hap_b1 : b1 ≠ (tl.eT2 ht1).2 := (tl.hMap _ (tl.eB_mem hu) _ (tl.eT2_mem ht1) hne_e.symm).2.2.2
          have hok_e := tl.hMok _ (tl.eT2_mem ht1)
          have hnot_ap : ¬ Apart (a0, b1) (tl.eT2 ht1) := fun hap =>
            bip_different_charges (p := (a0, b1)) tl.hf tl.hr tl.hb tl.hptf hsa0 hok1.2.1 hadj0
              hok_e.1 hok_e.2.1 hok_e.2.2 hap _ hch0 (tl.eT2_pick ht1 ▸ tl.pick_spec (tl.eT2_mem ht1))
          have ha0_eq : (tl.eT2 ht1).1 = a0 := by
            by_contra hne
            apply hnot_ap
            refine ⟨Ne.symm hne, ?_, ?_, hap_b1⟩
            · intro eq; change a0 = _ at eq; rw [eq, hok_e.2.1] at hsa0; exact Bool.false_ne_true hsa0.symm
            · intro eq; change b1 = _ at eq; have hsb : tl.side b1 = true := hok1.2.1
              rw [eq, hok_e.1] at hsb; exact Bool.false_ne_true hsb
          exact ⟨tl.eT2 ht1, tl.eT2_mem ht1, ha0_eq, Or.inr (Or.inr ⟨t1, ht1, ht1C, by rw [tl.eT2_pick ht1]⟩)⟩
      ·
        have hw0_inDs0 : w0 ∈ Ds0 := by
          by_contra hwo
          obtain ⟨g, hgF, hgo, v, hvD, rdv, _, hgw⟩ := path_exit_inside hpure_a0 sds0.1 hwo
          have hgK : g ∈ cone tl.L t1 :=
            cone_mem.mpr ⟨(List.mem_filter.mp hgF).1,
              (reaches_mono (fun x hx => (List.mem_filter.mp hx).1) hgw).trans
                ((Relation.ReflTransGen.single ⟨d, hdL, hrdw, rfl⟩).trans hd_to_t1)⟩
          have hgh : g = hs0 := bars0 g hgK hgo v hvD rdv
          obtain ⟨hgL, hgP⟩ := List.mem_filter.mp hgF
          exact ((tl.no_pure_and_gate hgL (hgh ▸ hop0)).1 (of_decide_eq_true hgP)).elim
        have ht1_notDs0 : t1 ∉ Ds0 := fun h =>
          Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht1 a0).symm.trans (sds0.2 _ h))
        have hhs0_C : hs0.1 ∈ C_d := by
          have hdK : d ∈ cone tl.L t1 := cone_mem.mpr ⟨hdL, hd_to_t1⟩
          by_cases hd0 : d.1 ∈ Ds0
          · have hd_to_t1_K : Reaches (cone tl.L t1) d.1 t1 := reaches_in_cone hd_to_t1 Relation.ReflTransGen.refl
            obtain ⟨g, hgK, hgo, v, hvD, rdv, hdv, _⟩ := path_exit_inside hd_to_t1_K hd0 ht1_notDs0
            have hgh : g = hs0 := bars0 g hgK hgo v hvD rdv
            have hr_d : rank tl.L u < rank tl.L d.1 := hr_w0.trans (link_rank tl.hr ⟨d, hdL, hrdw, rfl⟩)
            have hreach_d_hs0 : Reaches tl.L d.1 hs0.1 :=
              (reaches_mono (fun y hy => (cone_mem.mp (List.mem_filter.mp hy).1).1) hdv).tail
                ⟨hs0, hhs0L, hgh ▸ rdv, rfl⟩
            exact hreach_stay d.1 hs0.1 hreach_d_hs0 hr_d hdC
          · have hdh : d = hs0 := bars0 d hdK hd0 w0 hw0_inDs0 hrdw
            exact hdh ▸ hdC
        have ⟨Du1, sdu1, hu_inDu1, fu1, _⟩ := hfork1
        have hnot_read_u : ¬ Reads hs0 u :=
          tl.stop_cannot_read_fork ht1 hon0 hfork1 hstop0 hhs0_t1
        have hy0_notDu1 : y0s ∉ Du1 := by
          intro hyDu
          have hhs0_notDu : hs0.1 ∉ Du1 := fun h => Bool.false_ne_true (offB0.symm.trans (sdu1.2 _ h))
          exact hnot_read_u (fu1 hs0 hhs0K hhs0_notDu y0s hyDu ry0s ▸ ry0s)
        have hy0_notDs0 : y0s ∉ Ds0 := by
          intro hyDs
          have h1 : hs0.1 (pt a0.val) = true := by
            rw [ent_eq tl.hr.1 hhs0L, hop0]
            rcases rx0s with hA | hA <;> rcases ry0s with hB | hB
            · exact (hne_xy0 (hA.symm.trans hB)).elim
            · simp [bop, hA, hB, hx0a, sds0.2 y0s hyDs]
            · simp [bop, hA, hB, hx0a, sds0.2 y0s hyDs]
            · exact (hne_xy0 (hA.symm.trans hB)).elim
          exact Bool.false_ne_true (offA0.symm.trans h1)
        have hr_y0 : rank tl.L u < rank tl.L y0s := by
          have hy0_src : Src (cone tl.L t1) y0s := source_operand hK1 hhs0K ry0s
          have hy0_ne1 : y0s ≠ fun _ => true := by
            rcases ry0s with rfl | rfl
            · exact (red_no_const tl.hr hs0 hhs0L true).1
            · exact (red_no_const tl.hr hs0 hhs0L true).2
          have hpb_y0 := reaches_of_hot_in_cone tl.hr.1 hy0_src hy0_ne1 hy0b
          obtain ⟨g, hgK, hgo, v, hvD, rdv, _, hgy0⟩ := path_exit_inside hpb_y0 sdu1.1 hy0_notDu1
          have hvu := fu1 g hgK hgo v hvD rdv
          exact lt_of_lt_of_le (link_rank tl.hr ⟨g, (cone_mem.mp hgK).1, hvu ▸ rdv, rfl⟩)
            (reach_rank tl.hr (reaches_mono (fun x hx => (cone_mem.mp hx).1) hgy0))
        have hy0_C : y0s ∈ C_d := by
          by_contra hyo
          have hre := hA_in y0s hs0.1 ⟨hs0, hhs0L, ry0s, rfl⟩ hr_y0 hhs0_C hyo
          exact hw0P.2 ⟨b1, hok1.2.1, hre.1 ▸ hy0b⟩
        let Lgw := tl.L.filter fun g => decide (g ≠ gw)
        let Rout : Finset Fn := ((cone tl.L t1).map Prod.fst).toFinset.filter fun w => Reaches Lgw outE.1 w
        let Dbase : Finset Fn := Ds0 ∪ Du1 ∪ Rout
        have hout_ne_w0 : outE.1 ≠ w0 := fun eq => hout_ne_gw (output_unique tl.hr houtL hgwL (eq.trans hgw_eq.symm))
        have hRout_outC : ∀ w ∈ Rout, w ∉ C_d := fun w hw =>
          (hLgw_stay_out outE.1 w (Finset.mem_filter.mp hw).2 hr_out houtC hout_ne_w0).1
        have ht1_notDb : t1 ∉ Dbase := by
          simp only [Dbase, Finset.mem_union, not_or]
          exact ⟨⟨ht1_notDs0, fun h => Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht1 b1).symm.trans (sdu1.2 _ h))⟩,
                 fun h => hRout_outC t1 h ht1C⟩
        have hhs0_notDb : hs0.1 ∉ Dbase := by
          simp only [Dbase, Finset.mem_union, not_or]
          exact ⟨⟨hhs0_outD0, fun h => Bool.false_ne_true (offB0.symm.trans (sdu1.2 _ h))⟩,
                 fun h => hRout_outC hs0.1 h hhs0_C⟩
        have hy0_notDb : y0s ∉ Dbase := by
          simp only [Dbase, Finset.mem_union, not_or]
          exact ⟨⟨hy0_notDs0, hy0_notDu1⟩, fun h => hRout_outC y0s h hy0_C⟩
        have hDb_exit : ∀ g ∈ cone tl.L t1, g.1 ∉ Dbase → ∀ v ∈ Dbase, Reads g v →
            (g = hs0 ∧ v ∈ Ds0) ∨ g = inE := by
          intro g hg ho v hv rd
          simp only [Dbase, Finset.mem_union] at hv
          rcases hv with (hv0 | hvu) | hvr
          · exact Or.inl ⟨bars0 g hg (fun h => ho (by simp [Dbase, h])) v hv0 rd, hv0⟩
          · have hvu_eq := fu1 g hg (fun h => ho (by simp [Dbase, h])) v hvu rd
            have hg_io : g = inE ∨ g = outE := by
              rcases hc_in_t1.2.2 g hg (hvu_eq ▸ rd) with h | h <;> rcases hor_io with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl h
              · exact Or.inr h
              · exact Or.inr h
              · exact Or.inl h
            rcases hg_io with rfl | rfl
            · exact Or.inr rfl
            · exfalso; apply ho
              have hmem : g.1 ∈ Rout := Finset.mem_filter.mpr
                ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, rfl⟩), Relation.ReflTransGen.refl⟩
              simp [Dbase, hmem]
          · exfalso
            by_cases hgg : g = gw
            · apply ho; simp [Dbase, hgg, hgw_eq, hw0_inDs0]
            · apply ho
              have hmem : g.1 ∈ Rout := Finset.mem_filter.mpr
                ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, rfl⟩),
                 (Finset.mem_filter.mp hvr).2.tail ⟨g, List.mem_filter.mpr ⟨(cone_mem.mp hg).1, decide_eq_true hgg⟩, rd, rfl⟩⟩
              simp [Dbase, hmem]
        have hkill_hs0 : ∀ (D : Finset Fn), Dbase ⊆ D → t1 ∉ D →
            (∀ g ∈ cone tl.L t1, g.1 ∉ D → ∀ v ∈ D, Reads g v → g = hs0 ∨ g.1 (pr a0.val b1.val) = false) →
            False := by
          intro D hsub htD hex
          have hbel : Below hs0.1 t1 := by
            intro z hsz
            apply compare_outside (D := D) (y := pr a0.val b1.val) (z := z) _ (cone tl.L t1) hK1 _
              t1 (term_source (tl.hb.2.1 t1 ht1)) htD hon0
            · intro f htr ho hf
              rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
              · exact hf
              · rcases of_decide_eq_true hf with ha' | hb'
                · exact (ho (hsub (by simp [Dbase, ha' ▸ sds0.1]))).elim
                · exact (ho (hsub (by simp [Dbase, hb' ▸ sdu1.1]))).elim
            · intro g hg ho
              by_cases hgh : g = hs0
              · exact Or.inl (fun _ => hgh ▸ hsz)
              · by_cases hdead : g.1 (pr a0.val b1.val) = false
                · exact Or.inl (fun h => by rw [hdead] at h; exact (Bool.false_ne_true h).elim)
                · right
                  intro v hv rd _
                  rcases hex g hg ho v hv rd with rfl | h
                  · exact (hgh rfl).elim
                  · exact (hdead h).elim
          have hsink : ∀ v, ¬ Link tl.L hs0.1 v :=
            fun _ => safe_sink tl.hb (le_of_eq tl.hLT_eq) tl.hbest (fun z hz => (tl.hb.2.2 z).2 ⟨t1, ht1, hbel z hz⟩)
          exact hhs0_t1 (sink_reach hsink (cone_mem.mp hhs0K).2)
        have hkill_cold_w : ∀ (D : Finset Fn) (x : Fn) (w : Ent),
            Dbase ⊆ D → t1 ∉ D → hs0.1 ∉ D → y0s ∉ D →
            w ∈ cone tl.L t1 → w.1 ∉ D → w ≠ hs0 → Reads w x → x (pt b1.val) = true →
            w.1 (pt b1.val) = false → w.1 (pr a0.val b1.val) = true →
            (∀ g ∈ cone tl.L t1, g.1 ∉ D → ∀ v ∈ D, Reads g v → g = hs0 ∨ g = w) →
            False := by
          intro D x w hsub _ _ hy0D hwK hwo hwne rwx hxb hwb hwon hex
          have hwL : w ∈ tl.L := (cone_mem.mp hwK).1
          have hne_ops := red_operands_ne tl.hr w hwL
          obtain ⟨r, rwr, hne_xr⟩ : ∃ r, Reads w r ∧ x ≠ r := by
            rcases rwx with h | h
            · exact ⟨w.2.2.1, Or.inr rfl, h ▸ hne_ops⟩
            · exact ⟨w.2.1, Or.inl rfl, (h ▸ hne_ops).symm⟩
          have hw_and : w.2.2.2 = true := by
            cases hop : w.2.2.2
            · have : w.1 (pt b1.val) = true := by
                rw [ent_eq tl.hr.1 hwL, hop]; rcases rwx with h | h <;> simp [bop, h, hxb]
              exact (Bool.false_ne_true (hwb.symm.trans this)).elim
            · rfl
          have hweq : w.1 = fun y => x y && r y := and_operands tl.hr.1 hwL hw_and rwx rwr hne_xr
          have hrb : r (pt b1.val) = false := by
            have := hwb; simp only [hweq, hxb, Bool.true_and] at this; exact this
          have hron : r (pr a0.val b1.val) = true := by
            have := hwon; simp only [hweq, Bool.and_eq_true] at this; exact this.2
          have hr_notDs0 : r ∉ Ds0 := fun hrDs =>
            hwne (bars0 w hwK (fun h => hwo (hsub (by simp [Dbase, h]))) r hrDs rwr)
          have hra : r (pt a0.val) = false := by
            cases hh : r (pt a0.val)
            · rfl
            · exfalso
              have hr_src : Src (cone tl.L t1) r := source_operand hK1 hwK rwr
              have hhz : hs0.1 (fun _ => false) = false := by
                cases hz0 : hs0.1 (fun _ => false)
                · rfl
                · have := mono_ent hK1 hhs0K _ (pt a0.val) (by simp) hz0; simp [offA0] at this
              have awayA0 : Away a0.val (fun _ => false) (pt a0.val) := fun i hi => by simp [pt, hi]
              have hcut := cut_agree (cone_valid hK1 r) sds0.1 awayA0 (fun g hg ho v hv rd => by
                rw [bars0 g (cone_mem.mp hg).1 ho v hv rd, hhz, offA0]) r (term_source hr_src) hr_notDs0
              have hrz : r (fun _ => false) = false := by
                apply src_zero_false_of_ne_one tl.hr.1 (source_operand tl.hr.1 hwL rwr)
                rcases rwr with rfl | rfl
                · exact (red_no_const tl.hr w hwL true).1
                · exact (red_no_const tl.hr w hwL true).2
              rw [hrz, hh] at hcut; contradiction
          have hr_src : Src (cone tl.L t1) r := source_operand hK1 hwK rwr
          have hpa_r : Reaches (cone tl.L t1) (Proj a0.val) r :=
            reaches_input hK1 hr_src (pair_away a0.val b1.val) (by rw [hrb, hron]; decide)
          obtain ⟨g, hgK, hgo, v, hvD, rdv, _, hgr⟩ := path_exit_inside hpa_r sds0.1 hr_notDs0
          have hgh : g = hs0 := bars0 g hgK hgo v hvD rdv
          have hr_hs_lt_w : rank tl.L hs0.1 < rank tl.L w.1 :=
            lt_of_le_of_lt (reach_rank tl.hr (hgh ▸ reaches_mono (fun z hz => (cone_mem.mp hz).1) hgr))
              (link_rank tl.hr ⟨w, hwL, rwr, rfl⟩)
          have hr_y0_lt_hs : rank tl.L y0s < rank tl.L hs0.1 := link_rank tl.hr ⟨hs0, hhs0L, ry0s, rfl⟩
          have hy0_src : Src (cone tl.L t1) y0s := source_operand hK1 hhs0K ry0s
          have awayB1 : Away b1.val (fun _ => false) (pt b1.val) := fun i hi => by simp [pt, hi]
          have hcut := cut_agree (cone_valid hK1 y0s)
            (hsub (Finset.mem_union_left _ (Finset.mem_union_right _ sdu1.1))) awayB1 (fun g hg ho v hv rd => by
            exfalso
            have hgK := (cone_mem.mp hg).1
            have hle := reach_rank tl.hr (reaches_mono (fun z hz => (cone_mem.mp hz).1) (cone_mem.mp hg).2)
            rcases hex g hgK ho v hv rd with rfl | rfl <;> omega) y0s (term_source hy0_src) hy0D
          have hy0z : y0s (fun _ => false) = false := by
            apply src_zero_false_of_ne_one tl.hr.1 (source_operand tl.hr.1 hhs0L ry0s)
            rcases ry0s with rfl | rfl
            · exact (red_no_const tl.hr hs0 hhs0L true).1
            · exact (red_no_const tl.hr hs0 hhs0L true).2
          rw [hy0z, hy0b] at hcut; contradiction
        by_cases hin_inDb : inE.1 ∈ Dbase
        · exfalso
          exact hkill_hs0 Dbase (Finset.Subset.refl _) ht1_notDb (fun g hg ho v hv rd => by
            rcases hDb_exit g hg ho v hv rd with ⟨rfl, _⟩ | rfl
            · exact Or.inl rfl
            · exact (ho hin_inDb).elim)
        cases hin_b1 : inE.1 (pt b1.val)
        case false =>
          exfalso
          by_cases hin_hs : inE = hs0
          · exact hnot_read_u (hin_hs ▸ hin_rd)
          by_cases hin_on : inE.1 (pr a0.val b1.val) = false
          · exact hkill_hs0 Dbase (Finset.Subset.refl _) ht1_notDb (fun g hg ho v hv rd => by
              rcases hDb_exit g hg ho v hv rd with ⟨rfl, _⟩ | rfl
              · exact Or.inl rfl
              · exact Or.inr hin_on)
          · have hin_on' : inE.1 (pr a0.val b1.val) = true := by
              cases hh : inE.1 (pr a0.val b1.val)
              · exact (hin_on hh).elim
              · rfl
            exact hkill_cold_w Dbase u inE (Finset.Subset.refl _) ht1_notDb hhs0_notDb hy0_notDb
              hinK hin_inDb hin_hs hin_rd (fork_hot hfork1) hin_b1 hin_on'
              (fun g hg ho v hv rd => (hDb_exit g hg ho v hv rd).elim (fun h => Or.inl h.1) Or.inr)
        case true =>
          let rest (D : Finset Fn) := (cone tl.L t1).toFinset.filter fun g => g.1 ∉ D
          have walk : ∀ (m : ℕ) (D : Finset Fn) (x : Fn),
              (rest D).card = m → Dbase ⊆ D → t1 ∉ D → hs0.1 ∉ D →
              x ∈ D → x ∈ C_d → rank tl.L u < rank tl.L x → x (pt b1.val) = true →
              (∀ g ∈ cone tl.L t1, g.1 ∉ D → ∀ v ∈ D, Reads g v → (g = hs0 ∧ v ∈ Ds0) ∨ v = x) →
              ∃ e ∈ tl.M, e.1 = a0 ∧
                (e = tl.eB hu ∨
                 (∃ z ∈ tl.Q, z ∈ C_d ∧ rank tl.L u < rank tl.L z ∧ (tl.pick e).1 = .inl z) ∨
                 (∃ t ∈ tl.T, t ∈ C_d ∧ (tl.pick e).1 = .inr t)) := by
            intro m
            induction m using Nat.strong_induction_on with
            | ind m ih =>
              intro D x hm hDsub htD hhs0D hxD hxC hrx hxb hinv
              by_cases multi : ∃ g1 ∈ cone tl.L t1, ∃ g2 ∈ cone tl.L t1, g1 ≠ g2 ∧ Reads g1 x ∧ Reads g2 x
              · obtain ⟨g1, hg1, g2, hg2, hne12, rg1, rg2⟩ := multi
                have hxQ : x ∈ tl.Q := (tl.hQ x).mpr
                  ⟨g1, (cone_mem.mp hg1).1, g2, (cone_mem.mp hg2).1, hne12, rg1, rg2, t1,
                    (cone_mem.mp hg1).2, (cone_mem.mp hg2).2⟩
                have hxu : x ≠ u := fun eq => by rw [eq] at hrx; omega
                have hne_ex : tl.eB hxQ ≠ tl.eB hu := by
                  intro eq; have := congrArg tl.pick eq; rw [tl.eB_pick hxQ, tl.eB_pick hu] at this; simp [hxu] at this
                have hap := tl.hMap _ (tl.eB_mem hxQ) _ (tl.eB_mem hu) hne_ex
                have hokx := tl.hMok _ (tl.eB_mem hxQ)
                obtain ⟨tx, htx, onx, forkx⟩ := tl.eB_charge hxQ
                have hadj_x1 : tl.K.Adj (tl.eB hxQ).1 b1 :=
                  (bip_term_edge tl.hb tl.hptf htx (by rw [hok1.2.1, hokx.1]; decide)
                    (fork_transfer (cone_valid tl.hb.1 tx) (term_source (tl.hb.2.1 tx htx))
                      (bip_term_off tl.hb tl.hptf htx (tl.eB hxQ).2) (pair_comm _ _ ▸ onx) forkx hxb)).symm
                have hadj_0x : tl.K.Adj a0 (tl.eB hxQ).2 := by
                  apply bip_term_edge tl.hb tl.hptf ht1 (by rw [hsa0, hokx.2.1]; decide)
                  apply compare_outside (D := D) (y := pr a0.val b1.val) (z := pr a0.val (tl.eB hxQ).2.val) _
                    (cone tl.L t1) hK1 _ t1 (term_source (tl.hb.2.1 t1 ht1)) htD hon0
                  · intro f htr ho hf
                    rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
                    · exact hf
                    · rcases of_decide_eq_true hf with ha' | hb'
                      · exact (ho (hDsub (by simp [Dbase, ha' ▸ sds0.1]))).elim
                      · exact (ho (hDsub (by simp [Dbase, hb' ▸ sdu1.1]))).elim
                  · intro g hg ho
                    right
                    intro v hv rd _
                    rcases hinv g hg ho v hv rd with ⟨_, hv0⟩ | rfl
                    · exact pair_mono_left (src_mono hK1 (source_operand hK1 hg rd)) a0.val _ (sds0.2 v hv0)
                    · exact pair_mono_right (src_mono hK1 (source_operand hK1 hg rd)) a0.val _ (fork_hot forkx)
                by_cases hxa0 : (tl.eB hxQ).1 = a0
                · exact ⟨tl.eB hxQ, tl.eB_mem hxQ, hxa0, Or.inr (Or.inl ⟨x, hxQ, hxC, hrx, by rw [tl.eB_pick hxQ]⟩)⟩
                · exfalso
                  exact noRing4 tl.hf hadj0 hap.2.2.2 hadj_x1.symm (Ne.symm hxa0)
                    hokx.2.2 hap.2.2.2.symm hadj_0x.symm hxa0
              ·
                by_cases ex : ∃ w ∈ cone tl.L t1, w.1 ∉ D ∧ Reads w x
                swap
                · exfalso
                  exact hkill_hs0 D hDsub htD (fun g hg ho v hv rd => by
                    rcases hinv g hg ho v hv rd with ⟨rfl, _⟩ | rfl
                    · exact Or.inl rfl
                    · exact (ex ⟨g, hg, ho, rd⟩).elim)
                obtain ⟨w, hwK, hwo, rwx⟩ := ex
                have uniq : ∀ g ∈ cone tl.L t1, Reads g x → g = w := fun g hg rd => by
                  by_contra hne; exact multi ⟨g, hg, w, hwK, hne, rd, rwx⟩
                have hbar_w : ∀ g ∈ cone tl.L t1, g.1 ∉ D → ∀ v ∈ D, Reads g v → g = hs0 ∨ g = w := by
                  intro g hg ho v hv rd
                  rcases hinv g hg ho v hv rd with ⟨rfl, _⟩ | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (uniq g hg rd)
                cases hwb : w.1 (pt b1.val)
                case false =>
                  exfalso
                  by_cases hwh : w = hs0
                  · exact hkill_hs0 D hDsub htD (fun g hg ho v hv rd =>
                      (hbar_w g hg ho v hv rd).elim Or.inl (fun h => Or.inl (h.trans hwh)))
                  by_cases hwon : w.1 (pr a0.val b1.val) = false
                  · exact hkill_hs0 D hDsub htD (fun g hg ho v hv rd =>
                      (hbar_w g hg ho v hv rd).elim Or.inl (fun h => Or.inr (h ▸ hwon)))
                  · have hwon' : w.1 (pr a0.val b1.val) = true := by
                      cases hh : w.1 (pr a0.val b1.val)
                      · exact (hwon hh).elim
                      · rfl
                    have hy0D : y0s ∉ D := by
                      intro hm
                      rcases hinv hs0 hhs0K hhs0D y0s hm ry0s with ⟨_, hy0⟩ | hyx
                      · exact hy0_notDs0 hy0
                      · exact hwh (uniq hs0 hhs0K (hyx ▸ ry0s)).symm
                    exact hkill_cold_w D x w hDsub htD hhs0D hy0D hwK hwo hwh rwx hxb hwb hwon' hbar_w
                case true =>
                  let D' := insert w.1 D
                  have hlt : (rest D').card < m := by
                    rw [← hm]
                    apply Finset.card_lt_card
                    apply (Finset.ssubset_iff_of_subset ?_).2
                    · exact ⟨w, by simp [rest, hwK, hwo], by simp [rest, D']⟩
                    · intro g hg
                      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hg
                      exact Finset.mem_filter.mpr ⟨h1, fun h => h2 (Finset.mem_insert_of_mem h)⟩
                  have htD' : t1 ∉ D' := by
                    simp only [D', Finset.mem_insert, not_or]
                    exact ⟨fun eq => Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht1 b1).symm.trans (eq ▸ hwb)), htD⟩
                  have hhs0D' : hs0.1 ∉ D' := by
                    simp only [D', Finset.mem_insert, not_or]
                    exact ⟨fun eq => Bool.false_ne_true (offB0.symm.trans (eq ▸ hwb)), hhs0D⟩
                  have hwC : w.1 ∈ C_d := hA_out x w.1 ⟨w, (cone_mem.mp hwK).1, rwx, rfl⟩ hrx hxC
                  have hrw : rank tl.L u < rank tl.L w.1 :=
                    hrx.trans (link_rank tl.hr ⟨w, (cone_mem.mp hwK).1, rwx, rfl⟩)
                  refine ih _ hlt D' w.1 rfl (hDsub.trans (Finset.subset_insert _ _)) htD' hhs0D'
                    (Finset.mem_insert_self _ _) hwC hrw hwb ?_
                  intro g hg ho v hv rd
                  rcases Finset.mem_insert.mp hv with rfl | hv
                  · exact Or.inr rfl
                  · rcases hinv g hg (fun h => ho (Finset.mem_insert_of_mem h)) v hv rd with h | rfl
                    · exact Or.inl h
                    · exact (ho (uniq g hg rd ▸ Finset.mem_insert_self _ _)).elim
          refine walk _ (insert inE.1 Dbase) inE.1 rfl (Finset.subset_insert _ _) ?_ ?_
            (Finset.mem_insert_self _ _) hinC hr_in hin_b1 ?_
          · simp only [Finset.mem_insert, not_or]
            exact ⟨fun eq => Bool.false_ne_true ((bip_term_off tl.hb tl.hptf ht1 b1).symm.trans (eq ▸ hin_b1)), ht1_notDb⟩
          · simp only [Finset.mem_insert, not_or]
            exact ⟨fun eq => Bool.false_ne_true (offB0.symm.trans (eq ▸ hin_b1)), hhs0_notDb⟩
          · intro g hg ho v hv rd
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact Or.inr rfl
            · rcases hDb_exit g hg (fun h => ho (Finset.mem_insert_of_mem h)) v hv rd with h | rfl
              · exact Or.inl h
              · exact (ho (Finset.mem_insert_self _ _)).elim

theorem mask_down_keep (w : Fn) (B : List Ent) (_sw : Src B w) (A : List Ent)
    (valid : Valid (A ++ B)) :
    ∃ M, Valid M ∧ (∀ f, Src B f → Src M f) ∧ M.length ≤ (A ++ B).length ∧
      ((∃ e ∈ A, Reads e w) → M.length < (A ++ B).length) ∧
      ∀ f, Src (A ++ B) f → ∃ g, Src M g ∧ Masked w f g := by
  induction A with
  | nil =>
    refine ⟨B, valid, fun _ h => h, le_rfl, by simp, ?_⟩
    intro f sf
    by_cases h : f = w
    · subst f; exact ⟨Zero, Or.inl (Or.inl ⟨false, rfl⟩), masked_zero w⟩
    · exact ⟨f, sf, fun _ => id, fun _ _ => rfl, fun eq => (h eq).elim⟩
  | cons e A ih =>
    obtain ⟨M, hm, hkeep, bound, strict, src⟩ := ih valid.1
    obtain ⟨u, su, hu⟩ := src _ valid.2.2.1
    obtain ⟨v, sv, hv⟩ := src _ valid.2.2.2
    obtain ⟨N, hn, sub, hl, drop, g, sg, hg⟩ := put_masked hm valid.2.1 su sv hu hv
    refine ⟨N, hn, fun f sf => sub _ (hkeep f sf), ?_, ?_, ?_⟩
    · simp only [List.cons_append, List.length_cons]; omega
    · rintro ⟨d, hd, hh⟩
      simp only [List.cons_append, List.length_cons]
      rcases List.mem_cons.mp hd with rfl | hd
      · have := drop hh; omega
      · have := strict ⟨d, hd, hh⟩; omega
    · intro f sf
      have lift (hs : Src (A ++ B) f) : ∃ g, Src N g ∧ Masked w f g := by
        obtain ⟨v, sv, hv⟩ := src _ hs; exact ⟨v, sub _ sv, hv⟩
      rcases sf with ht | ⟨d, hd, rfl⟩
      · exact lift (Or.inl ht)
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨g, sg, hg⟩
      · exact lift (Or.inr ⟨d, hd, rfl⟩)

theorem case2_clean_branch_props (tl : TightLone) {w0 : Fn} (hw0V : w0 ∈ tl.V_verts) (hw0P : tl.PureA w0)
    {d : Ent} (hdL : d ∈ tl.L) (hrdw : Reads d w0)
    {C_d : Finset Fn} (hdC : d.1 ∈ C_d) (hw0_notC : w0 ∉ C_d)
    (hclosed : ∀ e ∈ tl.L, ∀ u, Reads e u → u ∈ C_d → e.1 ∈ C_d)
    (hentry : ∀ e ∈ tl.L, ∀ u, Reads e u → e.1 ∈ C_d → u ∈ C_d ∨ (u = w0 ∧ e = d)) :
    (∀ a b : Fin tl.N, Proj a.val ∈ C_d → Proj b.val ∈ C_d → w0 (pr a.val b.val) = false) ∧
    (∀ a b : Fin tl.N, tl.side a = false → tl.side b = true →
      ∀ t ∈ tl.T, t ∈ C_d → t (pr a.val b.val) = true →
        Proj b.val ∈ C_d ∧
        (Proj a.val ∉ C_d → ∀ a' : Fin tl.N, tl.side a' = false → w0 (pt a'.val) = true →
          t (pr a'.val b.val) = true ∧ tl.K.Adj a' b)) ∧
    (∀ u v : Fin tl.N, Proj u.val ∈ C_d → ∀ t ∈ tl.T, t ∉ C_d → t (pr u.val v.val) = false) ∧
    (∃ t ∈ tl.T, t ∈ C_d ∧ ∃ b : Fin tl.N, Proj b.val ∈ C_d ∧ tl.side b = true ∧
      ∀ a' : Fin tl.N, tl.side a' = false → w0 (pt a'.val) = true →
        t (pr a'.val b.val) = true ∧ tl.K.Adj a' b) := by
  classical
  have hw0_off_in : ∀ a b : Fin tl.N, Proj a.val ∈ C_d → Proj b.val ∈ C_d → w0 (pr a.val b.val) = false := by
    intro a b haC hbC
    have hcut := agree_outside (D := C_d) (y := fun _ => false) (z := pr a.val b.val) (by
      intro f htr ho
      rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
      · rfl
      · simp only [pr]
        have h1 : i ≠ a.val := fun eq => ho (eq ▸ haC)
        have h2 : i ≠ b.val := fun eq => ho (eq ▸ hbC)
        simp [h1, h2]) tl.L tl.hr.1 (by
      intro e he ho
      exact Or.inr ⟨fun h => (ho (hclosed e he _ (Or.inl rfl) h)).elim,
                    fun h => (ho (hclosed e he _ (Or.inr rfl) h)).elim⟩) w0 (tl.V_verts_src hw0V) hw0_notC
    rw [tl.V_verts_zero_false hw0V] at hcut
    exact hcut.symm
  have hout_T_off : ∀ u v : Fin tl.N, Proj u.val ∈ C_d → ∀ t ∈ tl.T, t ∉ C_d → t (pr u.val v.val) = false := by
    intro u v huC t ht htC
    have hcut := cut_agree tl.hr.1 huC (pair_away u.val v.val) (fun e he ho x hx rd =>
      (ho (hclosed e he x rd hx)).elim) t (tl.hb.2.1 t ht) htC
    rw [bip_term_off tl.hb tl.hptf ht v] at hcut
    exact hcut.symm
  let Dout : Finset Fn := tl.V_verts.filter fun w => w ∉ C_d
  have hDout_exit : ∀ e ∈ tl.L, e.1 ∉ Dout → ∀ x ∈ Dout, Reads e x → x = w0 ∧ e = d := by
    intro e he ho x hx rd
    have heC : e.1 ∈ C_d := by
      by_contra hno
      exact ho (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)), hno⟩)
    exact (hentry e he x rd heC).resolve_left (Finset.mem_filter.mp hx).2
  have hin_T_prop : ∀ a b : Fin tl.N, tl.side a = false → tl.side b = true →
      ∀ t ∈ tl.T, t ∈ C_d → t (pr a.val b.val) = true →
        Proj b.val ∈ C_d ∧
        (Proj a.val ∉ C_d → ∀ a' : Fin tl.N, tl.side a' = false → w0 (pt a'.val) = true →
          t (pr a'.val b.val) = true ∧ tl.K.Adj a' b) := by
    intro a b hsa hsb t ht htC hton
    have ht_notD : t ∉ Dout := fun hm => (Finset.mem_filter.mp hm).2 htC
    have hproj_mem (x : Fin tl.N) : Proj x.val ∈ tl.V_verts :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
    have hbC : Proj b.val ∈ C_d := by
      by_contra hbno
      have hbD : Proj b.val ∈ Dout := Finset.mem_filter.mpr ⟨hproj_mem b, hbno⟩
      by_cases haC : Proj a.val ∈ C_d
      ·
        have hw0_ab : w0 (pr a.val b.val) = false := by
          have hcut := cut_agree tl.hr.1 haC (pair_away a.val b.val) (fun e he ho x hx rd =>
            (ho (hclosed e he x rd hx)).elim) w0 (tl.V_verts_src hw0V) hw0_notC
          have hwb : w0 (pt b.val) = false := by
            cases hh : w0 (pt b.val)
            · rfl
            · exact (hw0P.2 ⟨b, hsb, hh⟩).elim
          exact hcut.symm.trans hwb
        have hw0_a : w0 (pt a.val) = false := by
          cases hh : w0 (pt a.val)
          · rfl
          · exfalso
            have hE_out' : ∀ p ∈ tl.E_wires, p.1 ∈ C_d → p.2 ∈ C_d := fun p hp hp1 => by
              obtain ⟨e, he, rd, heq⟩ := tl.A_edges_mem.mp (Finset.mem_sdiff.mp hp).1
              exact heq ▸ hclosed e he p.1 rd hp1
            exact (tl.pureA_backward_path hw0V hw0P hsa hh).2.2 C_d hE_out' hw0_notC haC
        have hcut := agree_outside (D := Dout) (y := pt a.val) (z := pr b.val a.val) (by
          intro f htr ho
          rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
          · rfl
          · have hib : i ≠ b.val := fun eq => ho (eq ▸ hbD)
            simp [pt, pr, hib]) tl.L tl.hr.1 (by
          intro e he ho
          exact Or.inr ⟨fun h1 => by rw [(hDout_exit e he ho _ h1 (Or.inl rfl)).1, pair_comm, hw0_a, hw0_ab],
                        fun h2 => by rw [(hDout_exit e he ho _ h2 (Or.inr rfl)).1, pair_comm, hw0_a, hw0_ab]⟩)
          t (tl.hb.2.1 t ht) ht_notD
        rw [bip_term_off tl.hb tl.hptf ht a, pair_comm, hton] at hcut
        contradiction
      ·
        obtain ⟨a0, hsa0, hw0a0⟩ := hw0P.1
        have haD : Proj a.val ∈ Dout := Finset.mem_filter.mpr ⟨hproj_mem a, haC⟩
        have hta0 : t (pt a0.val) = true := by
          apply compare_outside (D := Dout) (y := pr a.val b.val) (z := pt a0.val) _
            tl.L tl.hr.1 _ t (tl.hb.2.1 t ht) ht_notD hton
          · intro f htr ho hf
            rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
            · exact hf
            · rcases of_decide_eq_true hf with ha' | hb'
              · exact (ho (ha' ▸ haD)).elim
              · exact (ho (hb' ▸ hbD)).elim
          · intro e he ho
            right; intro x hx rd _
            rw [(hDout_exit e he ho x hx rd).1]; exact hw0a0
        rw [bip_term_off tl.hb tl.hptf ht a0] at hta0
        exact (Bool.false_ne_true hta0).elim
    refine ⟨hbC, fun ha_out a' hsa' hw0a' => ?_⟩
    have haD : Proj a.val ∈ Dout := Finset.mem_filter.mpr ⟨hproj_mem a, ha_out⟩
    have hton' : t (pr a'.val b.val) = true := by
      apply compare_outside (D := Dout) (y := pr a.val b.val) (z := pr a'.val b.val) _
        tl.L tl.hr.1 _ t (tl.hb.2.1 t ht) ht_notD hton
      · intro f htr ho hf
        rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
        · exact hf
        · rcases of_decide_eq_true hf with ha' | hb'
          · exact (ho (ha' ▸ haD)).elim
          · exact decide_eq_true (Or.inr hb')
      · intro e he ho
        right; intro x hx rd _
        rw [(hDout_exit e he ho x hx rd).1]
        exact pair_mono_left (src_mono tl.hr.1 (tl.V_verts_src hw0V)) a'.val b.val hw0a'
    exact ⟨hton', bip_term_edge tl.hb tl.hptf ht (by rw [hsa', hsb]; decide) hton'⟩
  have hex : ∃ t ∈ tl.T, t ∈ C_d ∧ ∃ b : Fin tl.N, Proj b.val ∈ C_d ∧ tl.side b = true ∧
      ∀ a' : Fin tl.N, tl.side a' = false → w0 (pt a'.val) = true →
        t (pr a'.val b.val) = true ∧ tl.K.Adj a' b := by
    by_contra hno
    have hall_in : ∀ t ∈ tl.T, t ∈ C_d → ∀ a b : Fin tl.N, tl.side a = false → tl.side b = true →
        t (pr a.val b.val) = true → Proj a.val ∈ C_d ∧ Proj b.val ∈ C_d := by
      intro t ht htC a b hsa hsb hton
      have hp := hin_T_prop a b hsa hsb t ht htC hton
      refine ⟨?_, hp.1⟩
      by_contra ha_out
      exact hno ⟨t, ht, htC, b, hp.1, hsb, hp.2 ha_out⟩
    let L_in := tl.L.filter fun e => decide (e.1 ∈ C_d)
    let L_out := tl.L.filter fun e => decide (e.1 ∉ C_d)
    obtain ⟨hv_cat, _⟩ := tl.clean_branch_reorder_valid C_d hclosed
    have hw0_src_out : Src L_out w0 := by
      rcases tl.V_verts_src hw0V with h | ⟨g, hgL, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨g, List.mem_filter.mpr ⟨hgL, decide_eq_true hw0_notC⟩, rfl⟩
    obtain ⟨M_tot, hvM, hkeep_out, _, strict, spec⟩ := mask_down_keep w0 L_out hw0_src_out L_in hv_cat
    have hd_in : d ∈ L_in := List.mem_filter.mpr ⟨hdL, decide_eq_true hdC⟩
    have hlt_tot : M_tot.length < (L_in ++ L_out).length := strict ⟨d, hd_in, hrdw⟩
    have hlen_split : L_in.length + L_out.length = tl.L.length := by
      have go : ∀ l : List Ent,
          (l.filter fun e => decide (e.1 ∈ C_d)).length +
          (l.filter fun e => decide (e.1 ∉ C_d)).length = l.length := by
        intro l
        induction l with
        | nil => simp
        | cons e l ih =>
          by_cases h : e.1 ∈ C_d <;> (simp [h] at ih ⊢; omega)
      exact go tl.L
    have hsrc_cat : ∀ t ∈ tl.T, Src (L_in ++ L_out) t := by
      intro t ht
      rcases tl.hb.2.1 t ht with h | ⟨g, hgL, rfl⟩
      · exact Or.inl h
      · by_cases hgC : g.1 ∈ C_d
        · exact Or.inr ⟨g, List.mem_append_left _ (List.mem_filter.mpr ⟨hgL, decide_eq_true hgC⟩), rfl⟩
        · exact Or.inr ⟨g, List.mem_append_right _ (List.mem_filter.mpr ⟨hgL, decide_eq_true hgC⟩), rfl⟩
    let gmap (t : Fn) : Fn :=
      if htC : t ∈ C_d then
        if hs : Src (L_in ++ L_out) t then (spec t hs).choose else Zero
      else t
    have hgmap_spec : ∀ t ∈ tl.T, Src M_tot (gmap t) ∧
        (∀ y, gmap t y = true → t y = true) ∧
        (∀ y, t ∈ C_d → w0 y = false → gmap t y = t y) ∧
        (t ∉ C_d → gmap t = t) := by
      intro t ht
      by_cases htC : t ∈ C_d
      · have hs := hsrc_cat t ht
        have hsp := (spec t hs).choose_spec
        simp only [gmap, dite_eq_left htC, dite_eq_left hs]
        exact ⟨hsp.1, hsp.2.1, fun y _ hw0y => hsp.2.2.1 y hw0y, fun h => (h htC).elim⟩
      · simp only [gmap, dite_eq_right htC]
        have hsrc_out : Src L_out t := by
          rcases tl.hb.2.1 t ht with h | ⟨g, hgL, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨g, List.mem_filter.mpr ⟨hgL, decide_eq_true htC⟩, rfl⟩
        exact ⟨hkeep_out t hsrc_out, fun _ h => h, fun _ h => (htC h).elim, fun _ => trivial⟩
    let U := tl.T.map gmap
    let f' : Fn := fun y => decide (∃ u ∈ U, u y = true)
    obtain ⟨L', hr', hL'le, cov', _⟩ := pruneE M_tot hvM
    have hb' : Bundle f' L' U := by
      refine ⟨hr'.1, fun u hu => ?_, fun y => by simp [f']⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      rcases (hgmap_spec t ht).1 with h | ⟨g, hg, hgeq⟩
      · exact Or.inl h
      · exact hgeq ▸ cov' g hg
    have hpt' : BipPT tl.side tl.K.Adj f' := by
      refine ⟨?_, ?_, ?_⟩
      · intro y z hyz hf'
        obtain ⟨u, hu, huy⟩ := of_decide_eq_true hf'
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
        exact decide_eq_true ⟨gmap t, List.mem_map_of_mem ht, src_mono hvM (hgmap_spec t ht).1 y z hyz huy⟩
      · intro a
        rw [decide_eq_false_iff_not]
        rintro ⟨u, hu, hua⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
        have := (hgmap_spec t ht).2.1 _ hua
        rw [bip_term_off tl.hb tl.hptf ht a] at this
        exact Bool.false_ne_true this
      · intro a b hab
        simp only [f', decide_eq_true_eq]
        constructor
        · rintro ⟨u, hu, huab⟩
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
          exact bip_term_edge tl.hb tl.hptf ht hab ((hgmap_spec t ht).2.1 _ huab)
        · intro hadj
          obtain ⟨t, ht, htab⟩ := bip_bundle_term tl.hb tl.hptf hab hadj
          refine ⟨gmap t, List.mem_map_of_mem ht, ?_⟩
          by_cases htC : t ∈ C_d
          · have hpair : Proj a.val ∈ C_d ∧ Proj b.val ∈ C_d := by
              cases hsa : tl.side a
              · have hsb : tl.side b = true := by
                  cases h : tl.side b
                  · exact (hab (hsa.trans h.symm)).elim
                  · rfl
                exact hall_in t ht htC a b hsa hsb htab
              · have hsb : tl.side b = false := by
                  cases h : tl.side b
                  · rfl
                  · exact (hab (hsa.trans h.symm)).elim
                have h := hall_in t ht htC b a hsb hsa (pair_comm _ _ ▸ htab)
                exact ⟨h.2, h.1⟩
            rw [(hgmap_spec t ht).2.2.1 _ htC (hw0_off_in a b hpair.1 hpair.2)]
            exact htab
          · rw [(hgmap_spec t ht).2.2.2 htC]; exact htab
    have hm := tl.hmin f' L' U hr' hb' hpt'
    have hUlen : U.length = tl.T.length := List.length_map _
    have hcat_len : (L_in ++ L_out).length = L_in.length + L_out.length := List.length_append
    have hLT := tl.hLT_eq
    omega
  exact ⟨hw0_off_in, hin_T_prop, hout_T_off, hex⟩

theorem case2_tree_gate_count (tl : TightLone) {w0 : Fn} {d : Ent} (hdL : d ∈ tl.L) (hrdw : Reads d w0)
    (hwdE : (w0, d.1) ∈ tl.E_wires)
    {E_no : Finset (Fn × Fn)} (hEno_sub : E_no ⊆ tl.E_wires)
    {C_d : Finset Fn} (hCd_def : C_d = tl.V_verts.filter fun x => EReach E_no d.1 x)
    (hdC : d.1 ∈ C_d) (hw0_notC : w0 ∉ C_d)
    (hclosed : ∀ e ∈ tl.L, ∀ u, Reads e u → u ∈ C_d → e.1 ∈ C_d)
    (hE_in : ∀ p ∈ tl.E_wires, p.2 ∈ C_d → p.1 ∈ C_d ∨ p = (w0, d.1))
    (hno_cross : ∀ p ∈ tl.D_drop, ¬ ((p.1 ∈ C_d ∧ p.2 ∉ C_d) ∨ (p.2 ∈ C_d ∧ p.1 ∉ C_d))) :
    (tl.L.filter fun e => decide (e.1 ∈ C_d)).length =
      (Finset.univ.filter fun v : Fin tl.N => Proj v.val ∈ C_d).card +
      (tl.Q.filter fun u => u ∈ C_d).card := by
  classical
  let V_d : Finset (Fin tl.N) := Finset.univ.filter fun v => Proj v.val ∈ C_d
  let L_d : List Ent := tl.L.filter fun e => decide (e.1 ∈ C_d)
  let Q_d : Finset Fn := tl.Q.filter fun u => u ∈ C_d
  let E_in : Finset (Fn × Fn) := tl.E_wires.filter fun p => p.1 ∈ C_d ∧ p.2 ∈ C_d
  let eC : Fin C_d.card ≃ {w : Fn // w ∈ C_d} := C_d.equivFin.symm
  let GC : SimpleGraph (Fin C_d.card) := {
    Adj := fun i j => EAdj E_in (eC i).1 (eC j).1
    symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
    loopless := ⟨fun i h => by
      have hp : ((eC i).1, (eC i).1) ∈ tl.A_edges :=
        Finset.mem_sdiff.mp (Finset.mem_filter.mp (h.elim id id)).1 |>.1
      obtain ⟨e, he, rd, heq⟩ := tl.A_edges_mem.mp hp
      have := link_rank tl.hr (show Link tl.L (eC i).1 (eC i).1 from ⟨e, he, rd, heq⟩)
      omega⟩
  }
  have hno_rev : ∀ p ∈ E_in, (p.2, p.1) ∉ E_in := by
    intro p hp hrev
    have h1 := link_rank tl.hr (tl.A_edges_mem.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1)
    have h2 := link_rank tl.hr (tl.A_edges_mem.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hrev).1).1)
    omega
  have hGC_edge_card : GC.edgeFinset.card = E_in.card := by
    symm
    refine Finset.card_bij (fun p _ =>
      if h : p.1 ∈ C_d ∧ p.2 ∈ C_d then s(eC.symm ⟨p.1, h.1⟩, eC.symm ⟨p.2, h.2⟩)
      else s(eC.symm ⟨d.1, hdC⟩, eC.symm ⟨d.1, hdC⟩)) ?_ ?_ ?_
    · intro p hp
      have h12 := (Finset.mem_filter.mp hp).2
      simp only [dite_eq_left h12, SimpleGraph.mem_edgeFinset]
      show EAdj E_in (eC (eC.symm ⟨p.1, h12.1⟩)).1 (eC (eC.symm ⟨p.2, h12.2⟩)).1
      simp only [Equiv.apply_symm_apply]
      exact Or.inl hp
    · intro p hp q hq heq
      have hp12 := (Finset.mem_filter.mp hp).2
      have hq12 := (Finset.mem_filter.mp hq).2
      simp only [dite_eq_left hp12, dite_eq_left hq12, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (congrArg Subtype.val (eC.symm.injective h1)) (congrArg Subtype.val (eC.symm.injective h2))
      · exfalso
        have e1 : p.1 = q.2 := congrArg Subtype.val (eC.symm.injective h1)
        have e2 : p.2 = q.1 := congrArg Subtype.val (eC.symm.injective h2)
        exact hno_rev p hp (by rw [e1, e2]; exact hq)
    · intro s hs
      refine Sym2.inductionOn s (fun i j hij => ?_) hs
      rw [SimpleGraph.mem_edgeFinset] at hij
      rcases hij with h1 | h2
      · refine ⟨((eC i).1, (eC j).1), h1, ?_⟩
        have h12 : (eC i).1 ∈ C_d ∧ (eC j).1 ∈ C_d := ⟨(eC i).2, (eC j).2⟩
        simp only [dite_eq_left h12]
        have hi : eC.symm ⟨(eC i).1, (eC i).2⟩ = i := eC.symm_apply_apply i
        have hj : eC.symm ⟨(eC j).1, (eC j).2⟩ = j := eC.symm_apply_apply j
        rw [hi, hj]
      · refine ⟨((eC j).1, (eC i).1), h2, ?_⟩
        have h12 : (eC j).1 ∈ C_d ∧ (eC i).1 ∈ C_d := ⟨(eC j).2, (eC i).2⟩
        simp only [dite_eq_left h12]
        have hi : eC.symm ⟨(eC i).1, (eC i).2⟩ = i := eC.symm_apply_apply i
        have hj : eC.symm ⟨(eC j).1, (eC j).2⟩ = j := eC.symm_apply_apply j
        rw [hi, hj, Sym2.eq_swap]
  have hGC_forest : Forest GC := by
    intro S hS
    by_contra hno
    push Not at hno
    obtain ⟨v0, hv0⟩ := hS
    have hdeg2 : ∀ v ∈ S, ∀ prev : Fin C_d.card, ∃ nxt ∈ S, nxt ≠ prev ∧ GC.Adj v nxt := by
      intro v hv prev
      obtain ⟨a, ha, b, hb, hva, hvb, hab⟩ := hno v hv
      by_cases hap : a = prev
      · exact ⟨b, hb, fun eq => hab (hap.trans eq.symm), hvb⟩
      · exact ⟨a, ha, hap, hva⟩
    let nextStep : (Fin C_d.card × Fin C_d.card) → (Fin C_d.card × Fin C_d.card) := fun ⟨prev, cur⟩ =>
      if h : cur ∈ S then (cur, (hdeg2 cur h prev).choose) else (cur, cur)
    let seq : ℕ → (Fin C_d.card × Fin C_d.card) := fun n => Nat.iterate nextStep n (v0, v0)
    let f : ℕ → Fin C_d.card := fun n => (seq n).2
    have hf_props : ∀ n, f n ∈ S ∧ GC.Adj (f n) (f (n + 1)) ∧ (0 < n → f (n + 1) ≠ f (n - 1)) := by
      have hstep : ∀ n, (seq n).2 ∈ S ∧ (0 < n → (seq n).1 = f (n - 1)) := by
        intro n
        induction n with
        | zero => exact ⟨hv0, fun h => by omega⟩
        | succ n ih =>
          have hseq : seq (n + 1) = nextStep (seq n) := Function.iterate_succ_apply' nextStep n (v0, v0)
          rw [hseq]; simp only [nextStep, dite_eq_left ih.1]
          exact ⟨(hdeg2 _ ih.1 _).choose_spec.1, fun _ => rfl⟩
      intro n
      have hseq : seq (n + 1) = nextStep (seq n) := Function.iterate_succ_apply' nextStep n (v0, v0)
      have hcur := (hstep n).1
      have hsp := (hdeg2 (seq n).2 hcur (seq n).1).choose_spec
      refine ⟨hcur, ?_, fun hn0 => ?_⟩
      · change GC.Adj (seq n).2 (seq (n + 1)).2; rw [hseq]; simp only [nextStep, dite_eq_left hcur]; exact hsp.2.2
      · change (seq (n + 1)).2 ≠ f (n - 1); rw [hseq]; simp only [nextStep, dite_eq_left hcur]
        rw [← (hstep n).2 hn0]; exact hsp.2.1
    have hex_rep : ∃ a b : ℕ, a < b ∧ f a = f b := by
      have hnotinj : ¬ Function.Injective (fun k : Fin (C_d.card + 1) => f k.val) := by
        intro hinj
        have := Fintype.card_le_of_injective _ hinj
        simp at this
      unfold Function.Injective at hnotinj
      push Not at hnotinj
      obtain ⟨i, j, hij, hne⟩ := hnotinj
      by_cases hlt : i.val < j.val
      · exact ⟨i.val, j.val, hlt, hij⟩
      · exact ⟨j.val, i.val, by have := Fin.val_ne_of_ne hne; omega, hij.symm⟩
    let P (len : ℕ) : Prop := 0 < len ∧ ∃ a, f a = f (a + len)
    have hP : ∃ len, P len := by
      obtain ⟨a, b, hab, heq⟩ := hex_rep
      exact ⟨b - a, by omega, a, by rw [show a + (b - a) = b by omega]; exact heq⟩
    let L0 := Nat.find hP
    obtain ⟨hL0_pos, a, ha_eq⟩ := Nat.find_spec hP
    change f a = f (a + L0) at ha_eq
    have hL0_ge3 : 3 ≤ L0 := by
      by_cases h1 : L0 = 1
      · rw [h1] at ha_eq; exact (GC.irrefl (ha_eq ▸ (hf_props a).2.1)).elim
      by_cases h2 : L0 = 2
      · rw [h2] at ha_eq
        exact ((hf_props (a + 1)).2.2 (by omega)
          (by rw [show a + 1 + 1 = a + 2 by omega, show a + 1 - 1 = a by omega]; exact ha_eq.symm)).elim
      omega
    have hmin_ne : ∀ k, 0 < k → k < L0 → f (a + k) ≠ f a := fun k hk1 hk2 heq =>
      Nat.find_min hP hk2 ⟨hk1, a, heq.symm⟩
    have hmin_ne1 : ∀ k, 1 < k → k < L0 → f (a + k) ≠ f (a + 1) := fun k hk1 hk2 heq =>
      Nat.find_min hP (show k - 1 < L0 by omega)
        ⟨by omega, a + 1, by rw [show a + 1 + (k - 1) = a + k by omega]; exact heq.symm⟩
    obtain ⟨e0, he0_in, he0_end⟩ : ∃ e0 ∈ E_in,
        (e0 = ((eC (f a)).1, (eC (f (a + 1))).1)) ∨ (e0 = ((eC (f (a + 1))).1, (eC (f a)).1)) := by
      rcases (hf_props a).2.1 with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    have hbuild_er : ∀ k, 1 ≤ k → k ≤ L0 →
        EReach (tl.E_wires.erase e0) (eC (f (a + 1))).1 (eC (f (a + k))).1 := by
      intro k hk1 hkL
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; exact Relation.ReflTransGen.refl
        · have hprev := ih (by omega) (by omega)
          have hstep := (hf_props (a + k)).2.1
          have hne_pair : s(f (a + k), f (a + k + 1)) ≠ s(f a, f (a + 1)) := by
            intro heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact hmin_ne k (by omega) (by omega) h1
            · by_cases hkl : k + 1 = L0
              · exact hmin_ne1 k (by omega) (by omega) h1
              · exact hmin_ne (k + 1) (by omega) (by omega) h2
          have hstep_er : EAdj (tl.E_wires.erase e0) (eC (f (a + k))).1 (eC (f (a + k + 1))).1 := by
            rcases hstep with h | h
            · left
              refine Finset.mem_erase.mpr ⟨fun eq => hne_pair ?_, (Finset.mem_filter.mp h).1⟩
              rcases he0_end with he0 | he0
              · rw [he0] at eq
                have h1 := eC.injective (Subtype.ext (Prod.mk.inj eq).1)
                have h2 := eC.injective (Subtype.ext (Prod.mk.inj eq).2)
                rw [h1, h2]
              · rw [he0] at eq
                have h1 := eC.injective (Subtype.ext (Prod.mk.inj eq).1)
                have h2 := eC.injective (Subtype.ext (Prod.mk.inj eq).2)
                rw [h1, h2, Sym2.eq_swap]
            · right
              refine Finset.mem_erase.mpr ⟨fun eq => hne_pair ?_, (Finset.mem_filter.mp h).1⟩
              rcases he0_end with he0 | he0
              · rw [he0] at eq
                have h1 := eC.injective (Subtype.ext (Prod.mk.inj eq).1)
                have h2 := eC.injective (Subtype.ext (Prod.mk.inj eq).2)
                rw [h1, h2, Sym2.eq_swap]
              · rw [he0] at eq
                have h1 := eC.injective (Subtype.ext (Prod.mk.inj eq).1)
                have h2 := eC.injective (Subtype.ext (Prod.mk.inj eq).2)
                rw [h1, h2]
          exact hprev.tail hstep_er
    have hcyc := hbuild_er L0 (by omega) le_rfl
    rw [← ha_eq] at hcyc
    have he0E : e0 ∈ tl.E_wires := (Finset.mem_filter.mp he0_in).1
    rcases he0_end with rfl | rfl
    · exact tl.E_wires_bridge he0E (EReach_symm hcyc)
    · exact tl.E_wires_bridge he0E hcyc
  have hGC_conn : ∀ i j : Fin C_d.card, GReach GC i j := by
    have hreach_in : ∀ x y, EReach E_no x y → x ∈ C_d →
        ∀ (hx : x ∈ C_d) (hy : y ∈ C_d), GReach GC (eC.symm ⟨x, hx⟩) (eC.symm ⟨y, hy⟩) := by
      intro x y hp
      induction hp with
      | refl => intro _ _ _; exact Relation.ReflTransGen.refl
      | @tail p q hxp step ih =>
        intro hxC hx' hqC
        have hpV : p ∈ tl.V_verts := by
          rcases step with h | h
          · exact (tl.A_edges_endpoints (Finset.mem_sdiff.mp (hEno_sub h)).1).1
          · exact (tl.A_edges_endpoints (Finset.mem_sdiff.mp (hEno_sub h)).1).2
        have hpC : p ∈ C_d := by
          rw [hCd_def] at hxC ⊢
          exact Finset.mem_filter.mpr ⟨hpV, (Finset.mem_filter.mp hxC).2.trans hxp⟩
        refine (ih hxC hx' hpC).tail ?_
        show EAdj E_in (eC (eC.symm ⟨p, hpC⟩)).1 (eC (eC.symm ⟨q, hqC⟩)).1
        simp only [Equiv.apply_symm_apply]
        rcases step with h | h
        · exact Or.inl (Finset.mem_filter.mpr ⟨hEno_sub h, hpC, hqC⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hEno_sub h, hqC, hpC⟩)
    intro i j
    have hi_r : EReach E_no d.1 (eC i).1 :=
      (Finset.mem_filter.mp (Eq.mp (congrArg (fun S => (eC i).1 ∈ S) hCd_def) (eC i).2)).2
    have hj_r : EReach E_no d.1 (eC j).1 :=
      (Finset.mem_filter.mp (Eq.mp (congrArg (fun S => (eC j).1 ∈ S) hCd_def) (eC j).2)).2
    have h1 := hreach_in d.1 (eC i).1 hi_r hdC hdC (eC i).2
    have h2 := hreach_in d.1 (eC j).1 hj_r hdC hdC (eC j).2
    have hi_eq : eC.symm ⟨(eC i).1, (eC i).2⟩ = i := eC.symm_apply_apply i
    have hj_eq : eC.symm ⟨(eC j).1, (eC j).2⟩ = j := eC.symm_apply_apply j
    rw [hi_eq] at h1; rw [hj_eq] at h2
    exact (GReach_symm h1).trans h2
  have hCpos : 1 ≤ C_d.card := Finset.card_pos.mpr ⟨d.1, hdC⟩
  have htreeC := tree_edgeCard GC hGC_forest hCpos hGC_conn
  rw [hGC_edge_card] at htreeC
  have hCd_split : C_d.card = V_d.card + L_d.length := by
    let C_proj := V_d.image fun v : Fin tl.N => Proj v.val
    let C_gate := (L_d.map Prod.fst).toFinset
    have hCeq : C_d = C_proj ∪ C_gate := by
      ext w
      simp only [Finset.mem_union, C_proj, C_gate, Finset.mem_image, V_d, Finset.mem_filter,
        Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map, L_d, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hwC
        have hwV : w ∈ tl.V_verts := by rw [hCd_def] at hwC; exact (Finset.mem_filter.mp hwC).1
        rcases Finset.mem_union.mp hwV with h1 | h2
        · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h1; exact Or.inl ⟨v, hwC, rfl⟩
        · obtain ⟨e, heL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2); exact Or.inr ⟨e, ⟨heL, hwC⟩, rfl⟩
      · rintro (⟨v, hvC, rfl⟩ | ⟨e, ⟨_, heC⟩, rfl⟩)
        · exact hvC
        · exact heC
    have hdisj_pg : Disjoint C_proj C_gate := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw1
      obtain ⟨e, heF, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hw2)
      exact tl.hr.2.1 e (List.mem_filter.mp heF).1 (Or.inr ⟨v.val, heq⟩)
    have hC_proj_card : C_proj.card = V_d.card :=
      Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (proj_inj h))
    have hLd_nodup : (L_d.map Prod.fst).Nodup := tl.hr.2.2.sublist (List.filter_sublist.map Prod.fst)
    have hC_gate_card : C_gate.card = L_d.length := by
      rw [List.toFinset_card_of_nodup hLd_nodup, List.length_map]
    rw [hCeq, Finset.card_union_of_disjoint hdisj_pg, hC_proj_card, hC_gate_card]
  let A_d : Finset (Fn × Fn) := tl.A_edges.filter fun p => p.2 ∈ C_d
  have hAd_card : A_d.card = 2 * L_d.length := by
    have hAd_eq : A_d = L_d.toFinset.biUnion fun e => {(e.2.1, e.1), (e.2.2.1, e.1)} := by
      ext ⟨u, v⟩
      simp only [A_d, Finset.mem_filter, tl.A_edges_mem, Finset.mem_biUnion, List.mem_toFinset,
        L_d, List.mem_filter, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨e, heL, rd, rfl⟩, heC⟩
        refine ⟨e, ⟨heL, heC⟩, ?_⟩
        rcases rd with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro ⟨e, ⟨heL, heC⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨⟨e, heL, Or.inl rfl, rfl⟩, heC⟩
        · exact ⟨⟨e, heL, Or.inr rfl, rfl⟩, heC⟩
    have hdisj_bi : (L_d.toFinset : Set Ent).PairwiseDisjoint
        (fun e => ({(e.2.1, e.1), (e.2.2.1, e.1)} : Finset (Fn × Fn))) := by
      intro e1 he1 e2 he2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      have h1 : p.2 = e1.1 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp1; rcases hp1 with rfl | rfl <;> rfl
      have h2 : p.2 = e2.1 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp2; rcases hp2 with rfl | rfl <;> rfl
      exact hne (output_unique tl.hr (List.mem_filter.mp (List.mem_toFinset.mp he1)).1
        (List.mem_filter.mp (List.mem_toFinset.mp he2)).1 (h1.symm.trans h2))
    rw [hAd_eq, Finset.card_biUnion hdisj_bi]
    have hsum : ∑ e ∈ L_d.toFinset, ({(e.2.1, e.1), (e.2.2.1, e.1)} : Finset (Fn × Fn)).card =
        ∑ _e ∈ L_d.toFinset, 2 := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hne_ops := red_operands_ne tl.hr e (List.mem_filter.mp (List.mem_toFinset.mp he)).1
      exact Finset.card_pair (fun eq => hne_ops (Prod.mk.inj eq).1)
    have hLd_nd : L_d.Nodup := (tl.hr.2.2.of_map Prod.fst).sublist List.filter_sublist
    rw [hsum, Finset.sum_const, smul_eq_mul, List.toFinset_card_of_nodup hLd_nd, Nat.mul_comm]
  let D_d : Finset (Fn × Fn) := tl.D_drop.filter fun p => p.2 ∈ C_d
  have hDd_card : D_d.card = Q_d.card := by
    have hDd_eq : D_d = Q_d.attach.image fun x => (x.1, (tl.c1 (Finset.mem_filter.mp x.2).1).1) := by
      ext p
      simp only [D_d, Finset.mem_filter, tl.D_drop_mem, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists, Q_d]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hcC⟩
        have huC : u ∈ C_d := by
          by_contra huo
          exact hno_cross (u, (tl.c1 hu).1) (tl.D_drop_mem.mpr ⟨u, hu, rfl⟩) (Or.inr ⟨hcC, huo⟩)
        exact ⟨u, ⟨hu, huC⟩, rfl⟩
      · rintro ⟨u, ⟨hu, huC⟩, rfl⟩
        have hrec := tl.c1_c2_reconv hu
        exact ⟨⟨u, hu, rfl⟩, hclosed (tl.c1 hu) hrec.1 u hrec.2.2.2.1 huC⟩
    rw [hDd_eq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Prod.fst h)), Finset.card_attach]
  have hAd_part : A_d = insert (w0, d.1) (E_in ∪ D_d) := by
    ext p
    simp only [A_d, E_in, D_d, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hpA, hp2C⟩
      by_cases hpD : p ∈ tl.D_drop
      · exact Or.inr (Or.inr ⟨hpD, hp2C⟩)
      · have hpE : p ∈ tl.E_wires := Finset.mem_sdiff.mpr ⟨hpA, hpD⟩
        rcases hE_in p hpE hp2C with hp1C | rfl
        · exact Or.inr (Or.inl ⟨hpE, hp1C, hp2C⟩)
        · exact Or.inl rfl
    · rintro (rfl | ⟨hpE, _, hp2C⟩ | ⟨hpD, hp2C⟩)
      · exact ⟨tl.A_edges_mem.mpr ⟨d, hdL, hrdw, rfl⟩, hdC⟩
      · exact ⟨(Finset.mem_sdiff.mp hpE).1, hp2C⟩
      · exact ⟨tl.D_drop_sub hpD, hp2C⟩
  have hnot_wd : (w0, d.1) ∉ E_in ∪ D_d := by
    simp only [E_in, D_d, Finset.mem_union, Finset.mem_filter, not_or]
    exact ⟨fun h => hw0_notC h.2.1, fun h => (Finset.mem_sdiff.mp hwdE).2 h.1⟩
  have hdisj_ED : Disjoint E_in D_d := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp1).1).2 (Finset.mem_filter.mp hp2).1
  rw [hAd_part, Finset.card_insert_of_notMem hnot_wd, Finset.card_union_of_disjoint hdisj_ED, hDd_card] at hAd_card
  change L_d.length = V_d.card + Q_d.card
  omega

theorem case2_pureA_branch (tl : TightLone) (hIH : ∀ tl' : TightLone, tl'.s0 < tl.s0 → False)
    {w0 : Fn} (hw0P : tl.PureA w0) {d1 d2 : Ent}
    (hd1 : d1 ∈ tl.L) (hd2 : d2 ∈ tl.L) (hd12 : d1 ≠ d2)
    (hrd1 : Reads d1 w0) (hrd2 : Reads d2 w0) : False := by
  classical
  have hw0V : w0 ∈ tl.V_verts := (tl.A_edges_endpoints (tl.A_edges_mem.mpr ⟨d1, hd1, hrd1, rfl⟩)).1
  have hw0_notQ : w0 ∉ tl.Q := fun hQ => hw0P.2 (tl.q_both hQ).2
  let readers : Finset Ent := tl.L.toFinset.filter fun d => Reads d w0
  have hd1R : d1 ∈ readers := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd1, hrd1⟩
  have hd2R : d2 ∈ readers := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd2, hrd2⟩
  have hreaders_E : ∀ d ∈ readers, (w0, d.1) ∈ tl.E_wires := by
    intro d hd
    obtain ⟨hdL', hrd⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr ⟨d, List.mem_toFinset.mp hdL', hrd, rfl⟩, ?_⟩
    intro hm
    obtain ⟨u, hu, heq⟩ := tl.D_drop_mem.mp hm
    exact hw0_notQ ((Prod.mk.inj heq).1 ▸ hu)
  let E_no : Finset (Fn × Fn) := tl.E_wires.filter fun p => p.1 ≠ w0 ∧ p.2 ≠ w0
  let C (d : Ent) : Finset Fn := tl.V_verts.filter fun x => EReach E_no d.1 x
  have hE_no_sub_erase : ∀ d ∈ readers, E_no ⊆ tl.E_wires.erase (w0, d.1) := by
    intro d _ p hp
    obtain ⟨hpE, hp1, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨fun eq => hp1 (congrArg Prod.fst eq), hpE⟩
  have hd_in_C : ∀ d ∈ readers, d.1 ∈ C d := by
    intro d hd
    have hdL := List.mem_toFinset.mp (Finset.mem_filter.mp hd).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hdL, rfl⟩)),
      Relation.ReflTransGen.refl⟩
  have hw0_notC : ∀ d ∈ readers, w0 ∉ C d := by
    intro d hd hm
    have hr := (Finset.mem_filter.mp hm).2
    exact tl.E_wires_bridge (hreaders_E d hd)
      (EReach_symm (EReach_mono (hE_no_sub_erase d hd) hr))
  have hC_disj : ∀ da ∈ readers, ∀ db ∈ readers, da ≠ db → Disjoint (C da) (C db) := by
    intro da hda db hdb hne
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have h1 : EReach E_no da.1 db.1 :=
      (Finset.mem_filter.mp hxa).2.trans (EReach_symm (Finset.mem_filter.mp hxb).2)
    have hdaL := List.mem_toFinset.mp (Finset.mem_filter.mp hda).1
    have hdbL := List.mem_toFinset.mp (Finset.mem_filter.mp hdb).1
    have hne_out : db.1 ≠ da.1 := fun eq => hne (output_unique tl.hr hdbL hdaL eq).symm
    have hdb_er : (w0, db.1) ∈ tl.E_wires.erase (w0, da.1) :=
      Finset.mem_erase.mpr ⟨fun eq => hne_out (Prod.mk.inj eq).2, hreaders_E db hdb⟩
    have hpath : EReach (tl.E_wires.erase (w0, da.1)) w0 da.1 :=
      (Relation.ReflTransGen.single (show EAdj _ w0 db.1 from Or.inl hdb_er)).trans
        (EReach_symm (EReach_mono (hE_no_sub_erase da hda) h1))
    exact tl.E_wires_bridge (hreaders_E da hda) hpath
  have hE_out : ∀ d ∈ readers, ∀ p ∈ tl.E_wires, p.1 ∈ C d → p.2 ∈ C d := by
    intro d hd p hp hp1
    by_contra hp2
    have hnot_no : p ∉ E_no := fun h =>
      hp2 (Finset.mem_filter.mpr ⟨(tl.A_edges_endpoints (Finset.mem_sdiff.mp hp).1).2,
        (Finset.mem_filter.mp hp1).2.tail (Or.inl h)⟩)
    have hp1_ne : p.1 ≠ w0 := fun eq => hw0_notC d hd (eq ▸ hp1)
    have hp2_eq : p.2 = w0 := by
      by_contra hp2_ne
      exact hnot_no (Finset.mem_filter.mpr ⟨hp, hp1_ne, hp2_ne⟩)
    have hne_wd : p ≠ (w0, d.1) := fun eq => hp1_ne (congrArg Prod.fst eq)
    have hp_er : p ∈ tl.E_wires.erase (w0, d.1) := Finset.mem_erase.mpr ⟨hne_wd, hp⟩
    have hpath : EReach (tl.E_wires.erase (w0, d.1)) w0 d.1 :=
      (Relation.ReflTransGen.single (show EAdj _ w0 p.1 from Or.inr (hp2_eq ▸ hp_er))).trans
        (EReach_symm (EReach_mono (hE_no_sub_erase d hd) (Finset.mem_filter.mp hp1).2))
    exact tl.E_wires_bridge (hreaders_E d hd) hpath
  have hE_in : ∀ d ∈ readers, ∀ p ∈ tl.E_wires, p.2 ∈ C d → p.1 ∈ C d ∨ p = (w0, d.1) := by
    intro d hd p hp hp2
    by_cases hp1 : p.1 ∈ C d
    · exact Or.inl hp1
    · right
      have hnot_no : p ∉ E_no := fun h =>
        hp1 (Finset.mem_filter.mpr ⟨(tl.A_edges_endpoints (Finset.mem_sdiff.mp hp).1).1,
          (Finset.mem_filter.mp hp2).2.tail (Or.inr h)⟩)
      have hp2_ne : p.2 ≠ w0 := fun eq => hw0_notC d hd (eq ▸ hp2)
      have hp1_eq : p.1 = w0 := by
        by_contra hp1_ne
        exact hnot_no (Finset.mem_filter.mpr ⟨hp, hp1_ne, hp2_ne⟩)
      by_contra hne_wd
      have hp_er : p ∈ tl.E_wires.erase (w0, d.1) := Finset.mem_erase.mpr ⟨hne_wd, hp⟩
      have hpath : EReach (tl.E_wires.erase (w0, d.1)) w0 d.1 :=
        (Relation.ReflTransGen.single (show EAdj _ w0 p.2 from Or.inl (hp1_eq ▸ hp_er))).trans
          (EReach_symm (EReach_mono (hE_no_sub_erase d hd) (Finset.mem_filter.mp hp2).2))
      exact tl.E_wires_bridge (hreaders_E d hd) hpath
  let I_cross : Finset Ent := readers.filter fun d =>
    ∃ p ∈ tl.D_drop, (p.1 ∈ C d ∧ p.2 ∉ C d) ∨ (p.2 ∈ C d ∧ p.1 ∉ C d)
  have hI_le1 : ∀ da ∈ I_cross, ∀ db ∈ I_cross, da = db := by
    intro da hda db hdb
    by_contra hne
    obtain ⟨hdaR, hca⟩ := Finset.mem_filter.mp hda
    obtain ⟨hdbR, hcb⟩ := Finset.mem_filter.mp hdb
    have hdaL := List.mem_toFinset.mp (Finset.mem_filter.mp hdaR).1
    have hdbL := List.mem_toFinset.mp (Finset.mem_filter.mp hdbR).1
    have hrda := (Finset.mem_filter.mp hdaR).2
    have hrdb := (Finset.mem_filter.mp hdbR).2
    obtain ⟨ua, hua, ta, hta, htaC, hall_a, hmaxa, houta, hpa⟩ :=
      tl.case2_I_cross_pins_X hw0V hw0P hdaL hrda (hd_in_C da hdaR) (hw0_notC da hdaR)
        (hE_out da hdaR) (hE_in da hdaR) hca
    obtain ⟨ub, hub, tb, htb, htbC, hall_b, hmaxb, houtb, hpb⟩ :=
      tl.case2_I_cross_pins_X hw0V hw0P hdbL hrdb (hd_in_C db hdbR) (hw0_notC db hdbR)
        (hE_out db hdbR) (hE_in db hdbR) hcb
    obtain ⟨a0, hsa0, hw0a0⟩ := hw0P.1
    obtain ⟨_, ea, heaM, hea1, hpa_case⟩ := hpa a0 hsa0 hw0a0
    obtain ⟨_, eb, hebM, heb1, hpb_case⟩ := hpb a0 hsa0 hw0a0
    have hdisj := hC_disj da hdaR db hdbR hne
    have hua_ne_ub : ua ≠ ub := by
      intro eq; subst eq
      obtain ⟨t0, ht0, _, hft0⟩ := tl.eB_charge hua
      exact Finset.disjoint_left.mp hdisj (hall_a t0 ht0 hft0) (hall_b t0 ht0 hft0)
    have hno_u_eq_z' : ∀ (dA dB : Ent) (hdAR : dA ∈ readers) (hdBR : dB ∈ readers),
        Disjoint (C dA) (C dB) →
        ∀ (uA : Fn) (uB : Fn),
          (uA ∉ C dA → ∃ outE ∈ tl.L, Reads outE uA ∧ (uA, outE.1) ∈ tl.E_wires ∧ Reaches tl.L outE.1 w0) →
          (∀ (u' : Fn) (hu' : u' ∈ tl.Q),
            ((u' ∈ C dB ∧ (tl.c1 hu').1 ∉ C dB) ∨ ((tl.c1 hu').1 ∈ C dB ∧ u' ∉ C dB)) →
            rank tl.L u' ≤ rank tl.L uB) →
          uA ∈ C dB → rank tl.L uB < rank tl.L uA → False := by
      intro dA dB _ hdBR hdj uA uB houtA hmaxB huAB hrgt
      have huA_notA : uA ∉ C dA := fun h => Finset.disjoint_left.mp hdj h huAB
      obtain ⟨outE, houtL, hout_rd, houtE_E, hout_w0⟩ := houtA huA_notA
      have hout_inB : outE.1 ∈ C dB := hE_out dB hdBR _ houtE_E huAB
      obtain ⟨g, hgL, hgo, v, hvB, rdv, hpv, _⟩ := path_exit_inside hout_w0 hout_inB (hw0_notC dB hdBR)
      have hvgD : (v, g.1) ∈ tl.D_drop := by
        by_contra hnoD
        exact hgo (hE_out dB hdBR (v, g.1)
          (Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr ⟨g, hgL, rdv, rfl⟩, hnoD⟩) hvB)
      obtain ⟨v', hv'Q, heq⟩ := tl.D_drop_mem.mp hvgD
      obtain ⟨rfl, hg_eq⟩ := Prod.mk.inj heq
      have hle := hmaxB v hv'Q (Or.inl ⟨hvB, hg_eq ▸ hgo⟩)
      have h1 := link_rank tl.hr (show Link tl.L uA outE.1 from ⟨outE, houtL, hout_rd, rfl⟩)
      have h2 := reach_rank tl.hr (reaches_mono (fun x hx => (List.mem_filter.mp hx).1) hpv)
      omega
    have hea_ne_eb : ea ≠ eb := by
      intro eq; subst eq
      rcases hpa_case with rfl | ⟨za, _, hzaC, hrza, hpa1⟩ | ⟨ta', _, hta'C, hpa1⟩ <;>
      rcases hpb_case with heq | ⟨zb, _, hzbC, hrzb, hpb1⟩ | ⟨tb', _, htb'C, hpb1⟩
      · have := congrArg tl.pick heq; rw [tl.eB_pick hua, tl.eB_pick hub] at this; simp [hua_ne_ub] at this
      · rw [tl.eB_pick hua] at hpb1; cases hpb1
        exact hno_u_eq_z' da db hdaR hdbR hdisj ua ub houta hmaxb hzbC hrzb
      · rw [tl.eB_pick hua] at hpb1; simp at hpb1
      · rw [heq, tl.eB_pick hub] at hpa1; cases hpa1
        exact hno_u_eq_z' db da hdbR hdaR hdisj.symm ub ua houtb hmaxa hzaC hrza
      · rw [hpa1] at hpb1; cases hpb1; exact Finset.disjoint_left.mp hdisj hzaC hzbC
      · rw [hpa1] at hpb1; simp at hpb1
      · rw [heq, tl.eB_pick hub] at hpa1; simp at hpa1
      · rw [hpa1] at hpb1; simp at hpb1
      · rw [hpa1] at hpb1; cases hpb1; exact Finset.disjoint_left.mp hdisj hta'C htb'C
    have hap := tl.hMap _ heaM _ hebM hea_ne_eb
    exact hap.1 (hea1.trans heb1.symm)
  obtain ⟨d, hdR, hd_clean, d', hd'R, hdd'⟩ :
      ∃ d ∈ readers, d ∉ I_cross ∧ ∃ d' ∈ readers, d' ≠ d := by
    by_cases h1 : d1 ∈ I_cross
    · have h2 : d2 ∉ I_cross := fun h2 => hd12 (hI_le1 d1 h1 d2 h2)
      exact ⟨d2, hd2R, h2, d1, hd1R, hd12⟩
    · exact ⟨d1, hd1R, h1, d2, hd2R, hd12.symm⟩
  have hdL : d ∈ tl.L := List.mem_toFinset.mp (Finset.mem_filter.mp hdR).1
  have hrdw : Reads d w0 := (Finset.mem_filter.mp hdR).2
  let C_d := C d
  have hclosed : ∀ e ∈ tl.L, ∀ u, Reads e u → u ∈ C_d → e.1 ∈ C_d := by
    intro e he u rdu huC
    by_cases hD : (u, e.1) ∈ tl.D_drop
    · by_contra heC; exact hd_clean (Finset.mem_filter.mpr ⟨hdR, (u, e.1), hD, Or.inl ⟨huC, heC⟩⟩)
    · exact hE_out d hdR (u, e.1) (Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr ⟨e, he, rdu, rfl⟩, hD⟩) huC
  have hentry : ∀ e ∈ tl.L, ∀ u, Reads e u → e.1 ∈ C_d → u ∈ C_d ∨ (u = w0 ∧ e = d) := by
    intro e he u rdu heC
    by_cases huC : u ∈ C_d
    · exact Or.inl huC
    · right
      have hnotD : (u, e.1) ∉ tl.D_drop := fun hD =>
        hd_clean (Finset.mem_filter.mpr ⟨hdR, (u, e.1), hD, Or.inr ⟨heC, huC⟩⟩)
      have hE := Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr ⟨e, he, rdu, rfl⟩, hnotD⟩
      rcases hE_in d hdR (u, e.1) hE heC with h | h
      · exact (huC h).elim
      · obtain ⟨huw, hed⟩ := Prod.mk.inj h
        exact ⟨huw, output_unique tl.hr he hdL hed⟩
  obtain ⟨hw0_off_in, hin_T_prop, hout_T_off, hex_d⟩ :=
    tl.case2_clean_branch_props hw0V hw0P hdL hrdw (hd_in_C d hdR) (hw0_notC d hdR) hclosed hentry
  obtain ⟨t_cov, ht_covT, ht_covC, b_cov, hb_covC, hsb_cov, hb_cov_adj⟩ := hex_d
  obtain ⟨b_sib, hb_sib_ne, hsb_sib, hb_sib_adj⟩ :
      ∃ b_sib : Fin tl.N, b_sib ≠ b_cov ∧ tl.side b_sib = true ∧
        ∀ a' : Fin tl.N, tl.side a' = false → w0 (pt a'.val) = true → tl.K.Adj a' b_sib := by
    have hdisj_dd' := hC_disj d hdR d' hd'R hdd'.symm
    have hd'L := List.mem_toFinset.mp (Finset.mem_filter.mp hd'R).1
    have hrd'w := (Finset.mem_filter.mp hd'R).2
    by_cases hcr' : d' ∈ I_cross
    · obtain ⟨u', hu', _, _, _, hall', _, _, hp'⟩ :=
        tl.case2_I_cross_pins_X hw0V hw0P hd'L hrd'w (hd_in_C d' hd'R) (hw0_notC d' hd'R)
          (hE_out d' hd'R) (hE_in d' hd'R) (Finset.mem_filter.mp hcr').2
      refine ⟨(tl.eB hu').2, ?_, (tl.hMok _ (tl.eB_mem hu')).2.1, fun a' hsa' hw0a' => (hp' a' hsa' hw0a').1⟩
      intro eq
      have hb_inC : Proj (tl.eB hu').2.val ∈ C_d := eq.symm ▸ hb_covC
      obtain ⟨t0, ht0, on0, hft0⟩ := tl.eB_charge hu'
      have hreach_t0 : Reaches tl.L (Proj (tl.eB hu').2.val) t0 :=
        reaches_input tl.hr.1 (tl.hb.2.1 t0 ht0) (pair_away _ _) (by rw [bip_term_off tl.hb tl.hptf ht0 (tl.eB hu').1, pair_comm, on0]; decide)
      have hreach_closed : ∀ x y, Reaches tl.L x y → x ∈ C_d → y ∈ C_d := by
        intro x y hp; induction hp with | refl => exact id | tail _ st ih => exact fun h => let ⟨e, he, rd, heq⟩ := st; heq ▸ hclosed e he _ rd (ih h)
      exact Finset.disjoint_left.mp hdisj_dd' (hreach_closed _ _ hreach_t0 hb_inC) (hall' t0 ht0 hft0)
    ·
      have hcl' : ∀ e ∈ tl.L, ∀ u, Reads e u → u ∈ C d' → e.1 ∈ C d' := by
        intro e he u rdu huC
        by_cases hD : (u, e.1) ∈ tl.D_drop
        · by_contra heC; exact hcr' (Finset.mem_filter.mpr ⟨hd'R, (u, e.1), hD, Or.inl ⟨huC, heC⟩⟩)
        · exact hE_out d' hd'R (u, e.1) (Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr ⟨e, he, rdu, rfl⟩, hD⟩) huC
      have hen' : ∀ e ∈ tl.L, ∀ u, Reads e u → e.1 ∈ C d' → u ∈ C d' ∨ (u = w0 ∧ e = d') := by
        intro e he u rdu heC
        by_cases huC : u ∈ C d'
        · exact Or.inl huC
        · right
          have hnotD : (u, e.1) ∉ tl.D_drop := fun hD =>
            hcr' (Finset.mem_filter.mpr ⟨hd'R, (u, e.1), hD, Or.inr ⟨heC, huC⟩⟩)
          rcases hE_in d' hd'R (u, e.1) (Finset.mem_sdiff.mpr ⟨tl.A_edges_mem.mpr ⟨e, he, rdu, rfl⟩, hnotD⟩) heC with h | h
          · exact (huC h).elim
          · exact ⟨(Prod.mk.inj h).1, output_unique tl.hr he hd'L (Prod.mk.inj h).2⟩
      obtain ⟨_, _, _, _, _, _, b2, hb2C, hsb2, hb2_adj⟩ :=
        tl.case2_clean_branch_props hw0V hw0P hd'L hrd'w (hd_in_C d' hd'R) (hw0_notC d' hd'R) hcl' hen'
      exact ⟨b2, fun eq => Finset.disjoint_left.mp hdisj_dd' (eq ▸ hb_covC) hb2C, hsb2,
        fun a' hsa' hw0a' => (hb2_adj a' hsa' hw0a').2⟩
  obtain ⟨x0, hsx0, hw0x0⟩ := hw0P.1
  have hX_uniq : ∀ a' : Fin tl.N, tl.side a' = false → w0 (pt a'.val) = true → a' = x0 := by
    intro a' hsa' hw0a'
    by_contra hne
    exact noRing4 tl.hf (hb_cov_adj x0 hsx0 hw0x0).2 hb_sib_ne (hb_cov_adj a' hsa' hw0a').2.symm (Ne.symm hne)
      (hb_sib_adj a' hsa' hw0a') hb_sib_ne.symm (hb_sib_adj x0 hsx0 hw0x0).symm hne
  let V_d : Finset (Fin tl.N) := Finset.univ.filter fun v => Proj v.val ∈ C_d
  let U_d : Finset (Fin tl.N) := insert x0 V_d
  let L_d : List Ent := tl.L.filter fun e => decide (e.1 ∈ C_d)
  let T_d : List Fn := tl.T.filter fun t => decide (t ∈ C_d)
  let Q_d : Finset Fn := tl.Q.filter fun u => u ∈ C_d
  have hx0_notV : x0 ∉ V_d := fun h =>
    (tl.pureA_backward_path hw0V hw0P hsx0 hw0x0).2.2 C_d (hE_out d hdR) (hw0_notC d hdR) (Finset.mem_filter.mp h).2
  have hUd_card : U_d.card = V_d.card + 1 := Finset.card_insert_of_notMem hx0_notV
  have h2Nd : 2 ≤ U_d.card := by
    have hbV : b_cov ∈ V_d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_covC⟩
    have hpos := Finset.card_pos.mpr ⟨b_cov, hbV⟩
    omega
  have hK_cut : ∀ u ∈ V_d, ∀ v : Fin tl.N, tl.K.Adj u v → v ∈ U_d := by
    intro u huV v huv
    by_cases hvV : v ∈ V_d
    · exact Finset.mem_insert_of_mem hvV
    · have huC : Proj u.val ∈ C_d := (Finset.mem_filter.mp huV).2
      have hvC : Proj v.val ∉ C_d := fun h => hvV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨t, ht, hton⟩ := bip_bundle_term tl.hb tl.hptf (tl.hbip u v huv) huv
      have htC : t ∈ C_d := by
        by_contra htno
        have := hout_T_off u v huC t ht htno
        rw [hton] at this; contradiction
      cases hsu : tl.side u
      · have hsv : tl.side v = true := by
          cases h : tl.side v
          · exact (tl.hbip u v huv (hsu.trans h.symm)).elim
          · rfl
        exact (hvC (hin_T_prop u v hsu hsv t ht htC hton).1).elim
      · have hsv : tl.side v = false := by
          cases h : tl.side v
          · rfl
          · exact (tl.hbip u v huv (hsu.trans h.symm)).elim
        have hvx0 : v = x0 := by
          by_contra hne
          have hw0v : w0 (pt v.val) = false := by
            cases hh : w0 (pt v.val)
            · rfl
            · exact (hne (hX_uniq v hsv hh)).elim
          have hw0_vu : w0 (pr v.val u.val) = false := by
            have hcut := cut_agree tl.hr.1 huC (pair_away u.val v.val) (fun e he ho x hx rd =>
              (ho (hclosed e he x rd hx)).elim) w0 (tl.V_verts_src hw0V) (hw0_notC d hdR)
            rw [pair_comm] at hcut
            exact hcut.symm.trans hw0v
          have hw0u : w0 (pt u.val) = false := by
            cases hh : w0 (pt u.val)
            · rfl
            · exact (hw0P.2 ⟨u, hsu, hh⟩).elim
          let Dout := tl.V_verts.filter fun w => w ∉ C_d
          have hvD : Proj v.val ∈ Dout :=
            Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩), hvC⟩
          have htD : t ∉ Dout := fun hm => (Finset.mem_filter.mp hm).2 htC
          have hcut := agree_outside (D := Dout) (y := pt u.val) (z := pr v.val u.val) (by
            intro f htr ho
            rcases htr with ⟨c, rfl⟩ | ⟨i, rfl⟩
            · rfl
            · have hiv : i ≠ v.val := fun eq => ho (eq ▸ hvD)
              simp [pt, pr, hiv]) tl.L tl.hr.1 (by
            intro e he ho
            have heC : e.1 ∈ C_d := by
              by_contra hno
              exact ho (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)), hno⟩)
            exact Or.inr ⟨fun h1 => by rw [(hentry e he _ (Or.inl rfl) heC).resolve_left (Finset.mem_filter.mp h1).2 |>.1, hw0u, hw0_vu],
                          fun h2 => by rw [(hentry e he _ (Or.inr rfl) heC).resolve_left (Finset.mem_filter.mp h2).2 |>.1, hw0u, hw0_vu]⟩)
            t (tl.hb.2.1 t ht) htD
          rw [bip_term_off tl.hb tl.hptf ht u, pair_comm, hton] at hcut
          contradiction
        exact hvx0 ▸ Finset.mem_insert_self _ _
  let eU : Fin U_d.card ≃ {v : Fin tl.N // v ∈ U_d} := U_d.equivFin.symm
  let emb : Fin U_d.card → Fin tl.N := fun i => (eU i).1
  have hemb_mem : ∀ i, emb i ∈ U_d := fun i => (eU i).2
  have hemb_inj : Function.Injective emb := fun i j h => eU.injective (Subtype.ext h)
  let Kd : SimpleGraph (Fin U_d.card) := {
    Adj := fun i j => tl.K.Adj (emb i) (emb j)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => tl.K.irrefl h⟩
  }
  have hKd_forest : Forest Kd := fun S hS => by
    obtain ⟨v, hv, hleaf⟩ := tl.hf (S.image emb) (hS.image emb)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨u, hu, fun a ha b hb hua hub =>
      hemb_inj (hleaf _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) hua hub)⟩
  have hKd_conn : ∀ i j : Fin U_d.card, GReach Kd i j := by
    have of_reach : ∀ {a b : Fin tl.N}, GReach tl.K a b →
        ∃ n : ℕ, ∃ f : ℕ → Fin tl.N, f 0 = a ∧ f n = b ∧ ∀ r < n, tl.K.Adj (f r) (f (r + 1)) := by
      intro a b h
      induction h with
      | refl => exact ⟨0, fun _ => a, rfl, rfl, fun _ hi => by omega⟩
      | @tail b' c' _ step ih =>
        obtain ⟨n, f, h0, hn, hadj⟩ := ih
        refine ⟨n + 1, fun r => if r ≤ n then f r else c', by simp [h0], by simp, fun r hr => ?_⟩
        by_cases hlt : r < n
        · simp only [show r ≤ n by omega, ↓reduceIte, show r + 1 ≤ n by omega]; exact hadj r hlt
        · have hreq : r = n := by omega
          rw [hreq]; simp only [le_refl, ↓reduceIte, show ¬ (n + 1 ≤ n) by omega, hn]; exact step
    have go : ∀ n : ℕ, ∀ f : ℕ → Fin tl.N, (∀ r < n, tl.K.Adj (f r) (f (r + 1))) →
        ∀ (h0 : f 0 ∈ U_d) (hn : f n ∈ U_d),
          GReach Kd (eU.symm ⟨f 0, h0⟩) (eU.symm ⟨f n, hn⟩) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro f hadj h0 hn
        by_cases hex : ∃ r, r < n ∧ f r ∉ U_d
        ·
          let outs := (Finset.range n).filter fun r => f r ∉ U_d
          have houts_ne : outs.Nonempty := by
            obtain ⟨r, hr, hfr⟩ := hex; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hfr⟩⟩
          let r := outs.min' houts_ne
          have hr_mem : r ∈ outs := Finset.min'_mem outs houts_ne
          have hr_lt : r < n := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
          have hfr : f r ∉ U_d := (Finset.mem_filter.mp hr_mem).2
          have hr0 : 0 < r := by
            by_contra h0r
            have hreq : r = 0 := by omega
            exact hfr (hreq ▸ h0)
          have hprev_in : f (r - 1) ∈ U_d := by
            by_contra hno
            have hm : r - 1 ∈ outs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hno⟩
            have := Finset.min'_le outs (r - 1) hm; omega
          have hprev_x0 : f (r - 1) = x0 := by
            rcases Finset.mem_insert.mp hprev_in with h | hV
            · exact h
            · exfalso
              have hadj' := hadj (r - 1) (by omega)
              rw [show r - 1 + 1 = r by omega] at hadj'
              exact hfr (hK_cut _ hV _ hadj')
          let rets := (Finset.range (n + 1)).filter fun s => r < s ∧ f s ∈ U_d
          have hrets_ne : rets.Nonempty :=
            ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr_lt, hn⟩⟩
          let s := rets.min' hrets_ne
          have hs_mem : s ∈ rets := Finset.min'_mem rets hrets_ne
          have hs_le : s ≤ n := by have := Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1; omega
          have hrs : r < s := (Finset.mem_filter.mp hs_mem).2.1
          have hfs_in : f s ∈ U_d := (Finset.mem_filter.mp hs_mem).2.2
          have hs_prev_out : f (s - 1) ∉ U_d := by
            by_cases hsr1 : s - 1 = r
            · rw [hsr1]; exact hfr
            · intro hin
              have hm : s - 1 ∈ rets := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hin⟩
              have := Finset.min'_le rets (s - 1) hm; omega
          have hfs_x0 : f s = x0 := by
            rcases Finset.mem_insert.mp hfs_in with h | hV
            · exact h
            · exfalso
              have hadj' := hadj (s - 1) (by omega)
              rw [show s - 1 + 1 = s by omega] at hadj'
              exact hs_prev_out (hK_cut _ hV _ hadj'.symm)
          let gap := s - (r - 1)
          have hgap : 2 ≤ gap := by omega
          let g : ℕ → Fin tl.N := fun t => if t ≤ r - 1 then f t else f (t + gap)
          have hg0 : g 0 = f 0 := by simp [g]
          have hgn : g (n - gap) = f n := by
            by_cases hle : n - gap ≤ r - 1
            · have hsn : s = n := by omega
              have hle' : n - gap = r - 1 := by omega
              simp only [g, hle', le_refl, ↓reduceIte, hprev_x0, ← hfs_x0, hsn]
            · simp only [g, ite_eq_right hle]; rw [show n - gap + gap = n by omega]
          have hgh0 : g 0 ∈ U_d := hg0.symm ▸ h0
          have hghn : g (n - gap) ∈ U_d := hgn.symm ▸ hn
          have hrec := ih (n - gap) (by omega) g (fun t ht => by
            by_cases h1 : t + 1 ≤ r - 1
            · simp only [g, show t ≤ r - 1 by omega, ↓reduceIte, h1]; exact hadj t (by omega)
            · by_cases h2 : t ≤ r - 1
              · have hteq : t = r - 1 := by omega
                subst hteq
                simp only [g, le_refl, ↓reduceIte, h1, hprev_x0]
                rw [show r - 1 + 1 + gap = s + 1 by omega, ← hfs_x0]
                exact hadj s (by omega)
              · simp only [g, h2, ↓reduceIte, show ¬ (t + 1 ≤ r - 1) by omega]
                rw [show t + 1 + gap = t + gap + 1 by omega]
                exact hadj (t + gap) (by omega)) hgh0 hghn
          have heq0 : (⟨g 0, hgh0⟩ : {v // v ∈ U_d}) = ⟨f 0, h0⟩ := Subtype.ext hg0
          have heqn : (⟨g (n - gap), hghn⟩ : {v // v ∈ U_d}) = ⟨f n, hn⟩ := Subtype.ext hgn
          rw [heq0, heqn] at hrec; exact hrec
        · have hall : ∀ r ≤ n, f r ∈ U_d := by
            intro r hr
            by_cases hlt : r < n
            · by_contra hno; exact hex ⟨r, hlt, hno⟩
            · exact (show r = n by omega) ▸ hn
          have hbuild : ∀ k (hk : k ≤ n),
              GReach Kd (eU.symm ⟨f 0, h0⟩) (eU.symm ⟨f k, hall k hk⟩) := by
            intro k
            induction k with
            | zero => intro _; exact Relation.ReflTransGen.refl
            | succ k ihk =>
              intro hk
              refine (ihk (by omega)).tail ?_
              change tl.K.Adj (eU (eU.symm ⟨f k, hall k (by omega)⟩)).1
                              (eU (eU.symm ⟨f (k + 1), hall (k + 1) hk⟩)).1
              simp only [Equiv.apply_symm_apply]
              exact hadj k (by omega)
          exact hbuild n le_rfl
    intro i j
    obtain ⟨n, f, h0, hn, hadj⟩ := of_reach (tl.hconn (emb i) (emb j))
    have h0U : f 0 ∈ U_d := h0.symm ▸ hemb_mem i
    have hnU : f n ∈ U_d := hn.symm ▸ hemb_mem j
    have hr := go n f hadj h0U hnU
    have hi : eU.symm ⟨f 0, h0U⟩ = i := by
      apply eU.injective; simp only [Equiv.apply_symm_apply]; exact Subtype.ext h0
    have hj : eU.symm ⟨f n, hnU⟩ = j := by
      apply eU.injective; simp only [Equiv.apply_symm_apply]; exact Subtype.ext hn
    rw [hi, hj] at hr; exact hr
  have hLd_eq : L_d.length = V_d.card + Q_d.card :=
    tl.case2_tree_gate_count hdL hrdw (hreaders_E d hdR) (Finset.filter_subset _ _) rfl
      (hd_in_C d hdR) (hw0_notC d hdR) hclosed (hE_in d hdR)
      (fun p hpD hc => hd_clean (Finset.mem_filter.mpr ⟨hdR, p, hpD, hc⟩))
  let k_d := Q_d.card + T_d.length
  have hTd_ne : T_d ≠ [] := List.ne_nil_of_mem (List.mem_filter.mpr ⟨ht_covT, decide_eq_true ht_covC⟩)
  have hk_d_pos : 1 ≤ k_d := by have := List.length_pos_iff.mpr hTd_ne; omega
  let Slots_d := (Q_d.disjSum T_d.toFinset) ×ˢ (Finset.univ : Finset Bool)
  let M_d : Finset (Fin tl.N × Fin tl.N) := tl.M.filter fun p => tl.pick p ∈ Slots_d
  have hMd_card : M_d.card = 2 * k_d := by
    have hSlots_sub : Slots_d ⊆ (tl.Q.disjSum tl.T.toFinset) ×ˢ (Finset.univ : Finset Bool) := by
      intro s hs
      simp only [Slots_d, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_disjSum] at hs ⊢
      rcases hs with ⟨u, hu, h⟩ | ⟨t, ht, h⟩
      · exact Or.inl ⟨u, (Finset.mem_filter.mp hu).1, h⟩
      · exact Or.inr ⟨t, List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht)).1, h⟩
    have hbij : M_d.image tl.pick = Slots_d := by
      ext s
      simp only [Finset.mem_image, M_d, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨_, hps⟩, rfl⟩; exact hps
      · intro hs
        obtain ⟨p, hpM, hpeq⟩ := tl.pick_surj s (hSlots_sub hs)
        exact ⟨p, ⟨hpM, hpeq.symm ▸ hs⟩, hpeq⟩
    have hinj : Set.InjOn tl.pick M_d := tl.pick_injOn.mono (Finset.filter_subset _ _)
    have h1 := Finset.card_image_of_injOn hinj
    rw [hbij] at h1
    have hTd_nd : T_d.Nodup := tl.hT_nodup.filter _
    simp only [Slots_d, Finset.card_product, Finset.card_disjSum, Finset.card_univ,
      Fintype.card_bool, List.toFinset_card_of_nodup hTd_nd] at h1
    omega
  have hMd_in_Ud : ∀ p ∈ M_d, p.1 ∈ U_d ∧ p.2 ∈ U_d := by
    intro p hp
    obtain ⟨hpM, hps⟩ := Finset.mem_filter.mp hp
    have hok := tl.hMok p hpM
    have hpc := tl.pick_spec hpM
    have ht_of_p : ∃ t ∈ tl.T, t ∈ C_d ∧ t (pr p.1.val p.2.val) = true := by
      simp only [Slots_d, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_disjSum] at hps
      rcases hh : tl.pick p with ⟨w | t, b⟩ <;> rw [hh] at hps hpc
      · obtain ⟨u, huQd, heq⟩ := hps.resolve_right (by rintro ⟨_, _, h⟩; simp at h)
        have hwu : u = w := Sum.inl.inj heq
        subst hwu
        have huC : u ∈ C_d := (Finset.mem_filter.mp huQd).2
        have hreach_cl : ∀ x y, Reaches tl.L x y → x ∈ C_d → y ∈ C_d := by
          intro x y hr; induction hr with | refl => exact id | tail _ st ih => exact fun h => let ⟨e, he, rd, heq⟩ := st; heq ▸ hclosed e he _ rd (ih h)
        cases b
        · obtain ⟨t, ht, hon, _, _, _, _, g, hgK, _, _, _, rdg, _⟩ := hpc
          have hgt := (cone_mem.mp hgK).2
          exact ⟨t, ht, hreach_cl _ _ hgt (hclosed g (cone_mem.mp hgK).1 u rdg huC), hon⟩
        · obtain ⟨t, ht, hon, _, _, _, _, g, hgK, _, _, _, rdg, _⟩ := hpc
          have hgt := (cone_mem.mp hgK).2
          exact ⟨t, ht, hreach_cl _ _ hgt (hclosed g (cone_mem.mp hgK).1 u rdg huC), hon⟩
      · obtain ⟨t', ht'T, heq⟩ := hps.resolve_left (by rintro ⟨_, _, h⟩; simp at h)
        have htt' : t' = t := Sum.inr.inj heq
        subst htt'
        obtain ⟨htT, htC⟩ := List.mem_filter.mp (List.mem_toFinset.mp ht'T)
        cases b
        · obtain ⟨_, w, hwL, ew, op, h1, h2⟩ := hpc
          have hon : t' (pr p.1.val p.2.val) = true := by
            rw [← ew, ent_eq tl.hr.1 hwL, op]
            have ml := src_mono tl.hr.1 (source_operand tl.hr.1 hwL (Or.inl rfl : Reads w w.2.1))
            have mr := src_mono tl.hr.1 (source_operand tl.hr.1 hwL (Or.inr rfl : Reads w w.2.2.1))
            simp [bop, pair_mono_left ml _ _ h1, pair_mono_right mr _ _ h2]
          exact ⟨t', htT, of_decide_eq_true htC, hon⟩
        · obtain ⟨_, w, hwL, ew, op, h1, h2⟩ := hpc
          have hon : t' (pr p.1.val p.2.val) = true := by
            rw [← ew, ent_eq tl.hr.1 hwL, op]
            have ml := src_mono tl.hr.1 (source_operand tl.hr.1 hwL (Or.inl rfl : Reads w w.2.1))
            have mr := src_mono tl.hr.1 (source_operand tl.hr.1 hwL (Or.inr rfl : Reads w w.2.2.1))
            simp [bop, pair_mono_right ml _ _ h1, pair_mono_left mr _ _ h2]
          exact ⟨t', htT, of_decide_eq_true htC, hon⟩
    obtain ⟨t, ht, htC, hton⟩ := ht_of_p
    have hp2C : Proj p.2.val ∈ C_d := (hin_T_prop p.1 p.2 hok.1 hok.2.1 t ht htC hton).1
    have hp2V : p.2 ∈ V_d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2C⟩
    exact ⟨hK_cut p.2 hp2V p.1 hok.2.2.symm, Finset.mem_insert_of_mem hp2V⟩
  let M' : Finset (Fin U_d.card × Fin U_d.card) := M_d.attach.image fun ⟨p, hp⟩ =>
    (eU.symm ⟨p.1, (hMd_in_Ud p hp).1⟩, eU.symm ⟨p.2, (hMd_in_Ud p hp).2⟩)
  have hM'card : M'.card = 2 * k_d := by
    rw [← hMd_card]
    refine (Finset.card_image_of_injective _ ?_).trans (Finset.card_attach)
    rintro ⟨⟨a1, a2⟩, _⟩ ⟨⟨b1, b2⟩, _⟩ heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    exact Subtype.ext (Prod.ext (congrArg Subtype.val (eU.symm.injective h1))
      (congrArg Subtype.val (eU.symm.injective h2)))
  have hM'ok : ∀ q ∈ M', tl.side (emb q.1) = false ∧ tl.side (emb q.2) = true ∧ Kd.Adj q.1 q.2 := by
    intro q hq
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hq
    have hok := tl.hMok p (Finset.mem_filter.mp hp).1
    have h1 : emb (eU.symm ⟨p.1, (hMd_in_Ud p hp).1⟩) = p.1 := congrArg Subtype.val (eU.apply_symm_apply _)
    have h2 : emb (eU.symm ⟨p.2, (hMd_in_Ud p hp).2⟩) = p.2 := congrArg Subtype.val (eU.apply_symm_apply _)
    exact ⟨by rw [h1]; exact hok.1, by rw [h2]; exact hok.2.1, by show tl.K.Adj _ _; rw [h1, h2]; exact hok.2.2⟩
  have hM'ap : ∀ q1 ∈ M', ∀ q2 ∈ M', q1 ≠ q2 → Apart q1 q2 := by
    intro q1 hq1 q2 hq2 hne
    obtain ⟨⟨p1, hp1⟩, _, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨⟨p2, hp2⟩, _, rfl⟩ := Finset.mem_image.mp hq2
    have hpne : p1 ≠ p2 := fun eq => hne (by subst eq; rfl)
    have hap := tl.hMap p1 (Finset.mem_filter.mp hp1).1 p2 (Finset.mem_filter.mp hp2).1 hpne
    exact ⟨fun h => hap.1 (congrArg Subtype.val (eU.symm.injective h)),
           fun h => hap.2.1 (congrArg Subtype.val (eU.symm.injective h)),
           fun h => hap.2.2.1 (congrArg Subtype.val (eU.symm.injective h)),
           fun h => hap.2.2.2 (congrArg Subtype.val (eU.symm.injective h))⟩
  let leaf : Fin U_d.card → Fn := fun i => if emb i = x0 then w0 else Proj (emb i).val
  have hleaf_w0 : ∃ i0 : Fin U_d.card, leaf i0 = w0 :=
    ⟨eU.symm ⟨x0, Finset.mem_insert_self _ _⟩, by
      have : emb (eU.symm ⟨x0, Finset.mem_insert_self _ _⟩) = x0 := congrArg Subtype.val (eU.apply_symm_apply _)
      simp [leaf, this]⟩
  have hRelV : RelValid leaf L_d := by
    have go : ∀ K : List Ent, (∀ e ∈ K, e ∈ tl.L) → Valid K →
        (∀ e ∈ K, ∀ c : Bool, e.2.1 ≠ (fun _ => c) ∧ e.2.2.1 ≠ (fun _ => c)) →
        RelValid leaf (K.filter fun e => decide (e.1 ∈ C_d)) := by
      intro K
      induction K with
      | nil => intro _ _ _; trivial
      | cons e K ih =>
        intro hsub hv hnc
        have tail := ih (fun g hg => hsub g (List.mem_cons_of_mem _ hg)) hv.1
          (fun g hg => hnc g (List.mem_cons_of_mem _ hg))
        by_cases heC : e.1 ∈ C_d
        · simp only [List.filter_cons, decide_eq_true heC]
          have heL := hsub e List.mem_cons_self
          have hop (u : Fn) (su : Src K u) (rdu : Reads e u) :
              RelSrc leaf (K.filter fun g => decide (g.1 ∈ C_d)) u := by
            rcases hentry e heL u rdu heC with huC | ⟨rfl, _⟩
            · rcases su with (⟨c, rfl⟩ | ⟨k, rfl⟩) | ⟨g, hg, rfl⟩
              · rcases rdu with h | h
                · exact ((hnc e List.mem_cons_self c).1 h).elim
                · exact ((hnc e List.mem_cons_self c).2 h).elim
              · have hkN := tl.hno_unused e heL k rdu
                have hkV : (⟨k, hkN⟩ : Fin tl.N) ∈ V_d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩
                let idx := eU.symm ⟨⟨k, hkN⟩, Finset.mem_insert_of_mem hkV⟩
                have hidx : emb idx = ⟨k, hkN⟩ := congrArg Subtype.val (eU.apply_symm_apply _)
                have hne_x0 : emb idx ≠ x0 := fun eq => hx0_notV (eq ▸ hidx ▸ hkV)
                exact Or.inl ⟨idx, by simp only [leaf, ite_eq_right hne_x0, hidx]⟩
              · exact Or.inr ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true huC⟩, rfl⟩
            · exact Or.inl hleaf_w0
          exact ⟨tail, hv.2.1, hop _ hv.2.2.1 (Or.inl rfl), hop _ hv.2.2.2 (Or.inr rfl)⟩
        · simpa [List.filter_cons, heC] using tail
    exact go tl.L (fun _ h => h) tl.hr.1 (red_no_const tl.hr)
  have hTd_src : ∀ t ∈ T_d, RelSrc leaf L_d t := by
    intro t ht
    obtain ⟨htT, htC⟩ := List.mem_filter.mp ht
    obtain ⟨wt, hwtL, ewt, _, _, _, _, _⟩ := tl.term_gate htT
    exact Or.inr ⟨wt, List.mem_filter.mpr ⟨hwtL, ewt.symm ▸ htC⟩, ewt⟩
  obtain ⟨Csub, hCm, hCs, hCev⟩ := bundle_to_circuit leaf L_d T_d hRelV hTd_ne hTd_src
  have hCpt : BipPT (fun i => tl.side (emb i)) Kd.Adj (W Csub U_d.card Csub.output) := by
    refine ⟨wire_mono Csub hCm _ _, ?_, ?_⟩
    · intro i
      change Csub.eval (List.ofFn fun j : Fin U_d.card => pt i.val j.val) = false
      rw [hCev (fun j => pt i.val j.val) (pt (emb i).val) (fun j => by
        simp only [leaf]
        by_cases hj : emb j = x0
        · simp only [ite_eq_left hj, pt]
          rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
          constructor
          · intro hw
            cases hsi : tl.side (emb i)
            · exact congrArg Fin.val (hemb_inj ((hX_uniq _ hsi hw).trans hj.symm)).symm
            · exact (hw0P.2 ⟨emb i, hsi, hw⟩).elim
          · intro h; rw [Fin.ext h.symm, hj]; exact hw0x0
        · simp only [ite_eq_right hj, Proj, pt, decide_eq_decide]
          exact ⟨fun h => congrArg Fin.val (hemb_inj (Fin.ext h)), fun h => by rw [Fin.ext h]⟩)]
      rw [decide_eq_false_iff_not]
      rintro ⟨t, ht, hton⟩
      have := bip_term_off tl.hb tl.hptf (List.mem_filter.mp ht).1 (emb i)
      rw [this] at hton; exact Bool.false_ne_true hton
    · intro i j hij
      change Csub.eval (List.ofFn fun a : Fin U_d.card => pr i.val j.val a.val) = true ↔ tl.K.Adj (emb i) (emb j)
      rw [hCev (fun a => pr i.val j.val a.val) (pr (emb i).val (emb j).val) (fun a => by
        simp only [leaf]
        by_cases ha : emb a = x0
        · simp only [ite_eq_left ha, pr]
          rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
          by_cases hia : a = i ∨ a = j
          · constructor
            · intro _
              rcases hia with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
            · intro _
              rcases hia with rfl | rfl
              · exact pair_mono_left (src_mono tl.hr.1 (tl.V_verts_src hw0V)) _ _ (ha.symm ▸ hw0x0)
              · exact pair_mono_right (src_mono tl.hr.1 (tl.V_verts_src hw0V)) _ _ (ha.symm ▸ hw0x0)
          · push Not at hia
            have hiV : emb i ∈ V_d := (Finset.mem_insert.mp (hemb_mem i)).resolve_left (fun h => hia.1 (hemb_inj (ha.trans h.symm)))
            have hjV : emb j ∈ V_d := (Finset.mem_insert.mp (hemb_mem j)).resolve_left (fun h => hia.2 (hemb_inj (ha.trans h.symm)))
            have hoff := hw0_off_in (emb i) (emb j) (Finset.mem_filter.mp hiV).2 (Finset.mem_filter.mp hjV).2
            rw [hoff]
            exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => h.elim (fun h => (hia.1 (Fin.ext h)).elim) (fun h => (hia.2 (Fin.ext h)).elim)⟩
        · simp only [ite_eq_right ha, Proj, pr, decide_eq_decide]
          exact ⟨fun h => h.elim (fun h => Or.inl (congrArg Fin.val (hemb_inj (Fin.ext h))))
                                 (fun h => Or.inr (congrArg Fin.val (hemb_inj (Fin.ext h)))),
                 fun h => h.elim (fun h => Or.inl (congrArg Fin.val (congrArg emb (Fin.ext h))))
                                 (fun h => Or.inr (congrArg Fin.val (congrArg emb (Fin.ext h))))⟩)]
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht, hton⟩
        exact bip_term_edge tl.hb tl.hptf (List.mem_filter.mp ht).1 hij hton
      · intro hadj
        obtain ⟨t, ht, hton⟩ := bip_bundle_term tl.hb tl.hptf hij hadj
        have htC : t ∈ C_d := by
          by_contra htno
          by_cases hi : emb i ∈ V_d
          · have := hout_T_off (emb i) (emb j) (Finset.mem_filter.mp hi).2 t ht htno
            rw [hton] at this; contradiction
          · have hix0 : emb i = x0 := (Finset.mem_insert.mp (hemb_mem i)).resolve_right hi
            have hj : emb j ∈ V_d := (Finset.mem_insert.mp (hemb_mem j)).resolve_left (fun hjx0 =>
              hij (by dsimp only; rw [hix0, hjx0]))
            have := hout_T_off (emb j) (emb i) (Finset.mem_filter.mp hj).2 t ht htno
            rw [pair_comm, hton] at this; contradiction
        exact ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true htC⟩, hton⟩
  have hs_lt : L_d.length + T_d.length - 1 < U_d.card - 1 + k_d := by
    have hTpos : 1 ≤ T_d.length := List.length_pos_iff.mpr hTd_ne
    omega
  obtain ⟨tl', htl'_s0⟩ := mk_tight_lone hKd_forest (fun _ _ h => tl.hbip _ _ h) h2Nd hKd_conn
    M' hk_d_pos hM'card hM'ok hM'ap Csub hCm (le_of_eq hCs) hCpt hs_lt
  have hLd_lt : L_d.length < tl.L.length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    have hd'L := List.mem_toFinset.mp (Finset.mem_filter.mp hd'R).1
    have hd'_notC : d'.1 ∉ C_d := fun hm =>
      Finset.disjoint_left.mp (hC_disj d hdR d' hd'R hdd'.symm) hm (hd_in_C d' hd'R)
    exact ⟨d', hd'L, by simp [hd'_notC]⟩
  have hTd_le : T_d.length ≤ tl.T.length := List.length_filter_le _ _
  have hlt_s0 : tl'.s0 < tl.s0 := by
    have := tl.hLT_eq; omega
  exact hIH tl' hlt_s0

end TightLone

theorem tight_lone_impossible : ∀ (m : ℕ) (tl : TightLone), tl.s0 = m → False := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro tl hm
    have hIH : ∀ tl' : TightLone, tl'.s0 < tl.s0 → False := fun tl' hlt => ih tl'.s0 (hm ▸ hlt) tl' rfl
    by_cases hA : ∃ w : Fn, tl.PureA w ∧ ∃ d1 ∈ tl.L, ∃ d2 ∈ tl.L, d1 ≠ d2 ∧ Reads d1 w ∧ Reads d2 w
    · obtain ⟨w, hwP, d1, hd1, d2, hd2, hne, r1, r2⟩ := hA
      exact tl.case2_pureA_branch hIH hwP hd1 hd2 hne r1 r2
    by_cases hB : ∃ w : Fn, tl.PureB w ∧ ∃ d1 ∈ tl.L, ∃ d2 ∈ tl.L, d1 ≠ d2 ∧ Reads d1 w ∧ Reads d2 w
    · obtain ⟨w, hwP, d1, hd1, d2, hd2, hne, r1, r2⟩ := hB
      have hwP_f : tl.flip.PureA w := by
        obtain ⟨⟨b, hsb, hb⟩, hno⟩ := hwP
        refine ⟨⟨b, by change (!tl.side b) = false; rw [hsb]; rfl, hb⟩, ?_⟩
        rintro ⟨a, hsa, ha⟩
        have hsa' : tl.side a = false := by
          change (!tl.side a) = true at hsa
          cases h : tl.side a
          · rfl
          · rw [h] at hsa; contradiction
        exact hno ⟨a, hsa', ha⟩
      exact tl.flip.case2_pureA_branch hIH hwP_f hd1 hd2 hne r1 r2
    · apply tl.case1_impossible
      · intro w hw d1 hd1 d2 hd2 r1 r2
        by_contra hne; exact hA ⟨w, hw, d1, hd1, d2, hd2, hne, r1, r2⟩
      · intro w hw d1 hd1 d2 hd2 r1 r2
        by_contra hne; exact hB ⟨w, hw, d1, hd1, d2, hd2, hne, r1, r2⟩

theorem lone_tree_lower : LoneTreeStatement := by
  intro s N side K _ hf hbip h2N hconn k M hk1 hMcard hMok hMap C hCm hCs hCpt
  by_contra hlt
  obtain ⟨tl, _⟩ := mk_tight_lone hf hbip h2N hconn M hk1 hMcard hMok hMap C hCm hCs hCpt (by omega)
  exact tight_lone_impossible tl.s0 tl rfl

end PEqualNP.Outside.L_meta_171408_aux

theorem PEqualNP.Outside.L_meta_171408 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ a b, adj a b = adj b a) → (∀ a, adj a a = false) →
    (∀ S : Finset (Fin n), S.Nonempty → ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, adj v a = true → adj v b = true → a = b) →
    ∀ s : ℕ,
      ((∃ T : Finset (Fin n), (∀ a b, adj a b = true → a ∈ T ∨ b ∈ T) ∧ (Finset.univ.filter (fun a : Fin n => ∃ b, adj a b = true)).card + (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card + T.card ≤ s + 1) →
        PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => adj u v) s) ∧
      (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => adj u v) s →
        ∃ T : Finset (Fin n), (∀ a b, adj a b = true → a ∈ T ∨ b ∈ T) ∧
          (Finset.univ.filter (fun a : Fin n => ∃ b, adj a b = true)).card + (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card + T.card ≤ s + 1 + (Finset.univ.filter (fun K : Finset (Fin n) => (let P := K.filter (fun v => 2 ≤ (Finset.univ.filter (fun w => adj v w = true)).card)
         K.Nonempty ∧ (∀ a ∈ K, ∀ b, adj a b = true → b ∈ K) ∧
         (∀ K' : Finset (Fin n), K' ⊆ K → K'.Nonempty → (∀ a ∈ K', ∀ b, adj a b = true → b ∈ K') → K' = K) ∧
         8 ≤ P.card ∧
         (P.filter (fun v => 3 ≤ (P.filter (fun w => adj v w = true)).card)).card = 2 ∧
         ∃ T : Finset (Fin n), (∀ a ∈ P, ∀ b ∈ P, adj a b = true → a ∈ T ∨ b ∈ T) ∧
           (∀ T' : Finset (Fin n), (∀ a ∈ P, ∀ b ∈ P, adj a b = true → a ∈ T' ∨ b ∈ T') → T.card ≤ T'.card) ∧
           T.card % 2 = 0))).card)
  ) := by
  intro n adj hs hl hf s
  constructor
  · rintro ⟨T, hT, hbd⟩
    exact PEqualNP.Outside.L_meta_171408_aux.forest_double_upper n adj hs hl s T hT
      (by convert hbd using 3 <;> exact congrArg Finset.card (by ext; simp))
  · intro hrep
    obtain ⟨T, hT, hbd⟩ := PEqualNP.Outside.L_meta_171408_aux.forest_double_lower
      PEqualNP.Outside.L_meta_171408_aux.lone_tree_lower n adj hs hl hf s hrep
    exact ⟨T, hT, Nat.le_trans
      (by convert hbd using 3 <;> exact congrArg Finset.card (by ext; simp))
      (Nat.le_add_right _ _)⟩
