import PEqualNP.Defs

namespace PEqualNP.Outside.Normal189
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev L (V : Type) := KLine V

def dom (a b : L V) : Prop := ∀ s∈a, ∃ t∈b,t⊆s
theorem refl (a : L V) : dom a a := fun s h => ⟨s,h,fun _ e => e⟩
def keep (a : L V) (t : KTerm V) := a.filter (fun s => ¬ t⊆s)
def opp (t : KTerm V) := t.image (fun l => (l.1,!l.2))
def side (b : L V) (t : KTerm V) := b.filter (fun s => Disjoint s (opp t))

theorem keepDom {a a' : L V} {t : KTerm V} (h : dom a' a) : dom (keep a' t) (a.erase t) := by
 intro s hs
 obtain ⟨sa,ns⟩ := Finset.mem_filter.mp hs
 obtain ⟨r,hr,sub⟩ := h s sa
 exact ⟨r,Finset.mem_erase.mpr ⟨fun eq => ns (eq ▸ sub),hr⟩,sub⟩

theorem sideDom {b b' : L V} {t : KTerm V} (h : dom b' b) :
    dom (side b' t) (b \ t.image (fun l => ({(l.1,!l.2)} : KTerm V))) := by
 intro s hs
 obtain ⟨sb,dis⟩ := Finset.mem_filter.mp hs
 obtain ⟨r,hr,sub⟩ := h s sb
 refine ⟨r,Finset.mem_sdiff.mpr ⟨hr,?_⟩,sub⟩
 intro e
 obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp e
 have h1 : (l.1,!l.2) ∈ s := sub (Finset.mem_singleton_self _)
 have h2 : (l.1,!l.2) ∈ opp t := Finset.mem_image.mpr ⟨l,hl,rfl⟩
 exact Finset.disjoint_left.mp dis h1 h2

theorem unionDom {a a' b b' : L V} (h : dom a a') (k : dom b b') : dom (a∪b) (a'∪b') := by
 intro s hs
 rcases Finset.mem_union.mp hs with e|e
 · obtain ⟨t,ht,sub⟩ := h s e
   exact ⟨t,Finset.mem_union_left _ ht,sub⟩
 · obtain ⟨t,ht,sub⟩ := k s e
   exact ⟨t,Finset.mem_union_right _ ht,sub⟩

inductive Gen (F : Set (L V)) : List (L V) → Prop where
 | nil : Gen F []
 | ax {a p} : Gen F p → a∈F → Gen F (a::p)
 | join {a b p} (t u : KTerm V) : Gen F p → a∈p → b∈p → (t∪u).card≤2 →
   Gen F ((keep a t ∪ keep b u ∪ {t∪u})::p)
 | cut {a b p} (t : KTerm V) : Gen F p → a∈p → b∈p → t.card≤2 →
   Gen F ((keep a t ∪ side b t)::p)

def tracks (p q : List (L V)) : Prop := ∀ x∈p, ∃ y∈q, dom y x
theorem push {p q : List (L V)} {r s : L V} (h : tracks p q) (e : dom r s) : tracks (s::p) (r::q) := by
 intro x hx
 rcases List.mem_cons.mp hx with eq|hm
 · exact ⟨r,List.mem_cons_self,eq ▸ e⟩
 · obtain ⟨y,hy,dy⟩ := h x hm
   exact ⟨y,List.mem_cons_of_mem _ hy,dy⟩

inductive Priced (F : Set (L V)) : List (L V) → ℕ → Prop where
 | nil : Priced F [] 0
 | ax {p b r} : Priced F p b → r∈F → Priced F (r::p) (b+1)
 | weak {p b a r} : Priced F p b → a∈p → a⊆r → Priced F (r::p) b
 | elim {p b a r} : Priced F p b → a∈p → IsResKAndElim a r → Priced F (r::p) b
 | join {p sz a b r} : Priced F p sz → a∈p → b∈p → IsResKAndIntro a b r →
   (∀ t∈r,t.card≤2) → Priced F (r::p) (sz+1)
 | cut {p sz a b r} : Priced F p sz → a∈p → b∈p → IsResKCut a b r →
   (∀ t∈a,t.card≤2) → Priced F (r::p) (sz+1)

theorem skip {p q : List (L V)} {r : L V} (h : tracks p q) (hr : ∃y∈q,dom y r) : tracks (r::p) q := by
 intro x hx
 rcases List.mem_cons.mp hx with rfl|e
 · exact hr
 · exact h x e

theorem normalize {F : Set (L V)} {p : List (L V)} {budget : ℕ} (h : Priced F p budget) :
    ∃ q, Gen F q ∧ q.length=budget ∧ tracks p q := by
 induction h with
 | nil => exact ⟨[],.nil,rfl,by simp [tracks]⟩
 | ax h hf ih =>
   obtain ⟨q,g,n,d⟩ := ih
   exact ⟨_::q,.ax g hf,by simp [n],push d (refl _)⟩
 | weak h ha hw ih =>
   obtain ⟨q,g,n,d⟩ := ih
   obtain ⟨y,hy,dy⟩ := d _ ha
   refine ⟨q,g,n,skip d ⟨y,hy,?_⟩⟩
   intro s hs
   obtain ⟨t,ht,sub⟩ := dy s hs
   exact ⟨t,hw ht,sub⟩
 | elim h ha hel ih =>
   obtain ⟨q,g,n,d⟩ := ih
   obtain ⟨y,hy,dy⟩ := d _ ha
   obtain ⟨t,u,ht,sub,_,rfl⟩ := hel
   refine ⟨q,g,n,skip d ⟨y,hy,?_⟩⟩
   intro s hs
   obtain ⟨v,hv,sv⟩ := dy s hs
   by_cases e : v=t
   · subst v; exact ⟨u,by simp,fun _ h => sv (sub h)⟩
   · exact ⟨v,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,hv⟩),sv⟩
 | join h ha hb hi wf ih =>
   obtain ⟨q,g,n,d⟩ := ih
   obtain ⟨x,hx,dx⟩ := d _ ha
   obtain ⟨y,hy,dy⟩ := d _ hb
   obtain ⟨t,u,ht,hu,rfl⟩ := hi
   have wt := wf (t∪u) (by simp)
   exact ⟨_::q,.join t u g hx hy wt,by simp [n],
     push d (unionDom (unionDom (keepDom dx) (keepDom dy)) (refl _))⟩
 | cut h ha hb hc wf ih =>
   obtain ⟨q,g,n,d⟩ := ih
   obtain ⟨x,hx,dx⟩ := d _ ha
   obtain ⟨y,hy,dy⟩ := d _ hb
   obtain ⟨t,ht,_,_,rfl⟩ := hc
   exact ⟨_::q,.cut t g hx hy (wf t ht),by simp [n],push d (unionDom (keepDom dx) (sideDom dy))⟩

theorem resK_lines_card {V : Type} [DecidableEq V] {k : ℕ} {F : Set (KLine V)} {π : List (KLine V)}
    (h : IsResKDerivation k F π) : ∀ L ∈ π, ∀ T ∈ L, T.card ≤ k := by
  induction h with
  | nil => intro L hL; simp at hL
  | ax _ _ hk ih =>
    intro L hL
    rcases List.mem_cons.mp hL with rfl | hL
    · exact hk
    · exact ih L hL
  | weak _ _ _ hk ih =>
    intro L hL
    rcases List.mem_cons.mp hL with rfl | hL
    · exact hk
    · exact ih L hL
  | andIntro _ _ _ _ hk ih =>
    intro L hL
    rcases List.mem_cons.mp hL with rfl | hL
    · exact hk
    · exact ih L hL
  | @andElim π C R _ hC hel ih =>
    intro L hL
    rcases List.mem_cons.mp hL with hLR | hL
    · obtain ⟨T, T', hT, hsub, -, hR⟩ := hel
      rw [hLR, hR]
      intro S hS
      rcases Finset.mem_union.mp hS with hS | hS
      · exact ih C hC S (Finset.mem_of_mem_erase hS)
      · rw [Finset.mem_singleton.mp hS]
        exact (Finset.card_le_card hsub).trans (ih C hC T hT)
    · exact ih L hL
  | @cut π C D R _ hC hD hcut ih =>
    intro L hL
    rcases List.mem_cons.mp hL with hLR | hL
    · obtain ⟨T, -, -, -, hR⟩ := hcut
      rw [hLR, hR]
      intro S hS
      rcases Finset.mem_union.mp hS with hS | hS
      · exact ih C hC S (Finset.mem_of_mem_erase hS)
      · exact ih D hD S (Finset.mem_sdiff.mp hS).1
    · exact ih L hL


theorem priced {F : Set (L V)} {p : List (L V)} (h : IsResKDerivation 2 F p) :
    ∃ b≤p.length, Priced F p b := by
 induction h with
 | nil => exact ⟨0,by simp,.nil⟩
 | ax h hf wf ih =>
   obtain ⟨b,k,e⟩ := ih
   exact ⟨b+1,by simpa using k,.ax e hf⟩
 | weak h ha hw wf ih =>
   obtain ⟨b,k,e⟩ := ih
   exact ⟨b,by simp only [List.length_cons]; omega,.weak e ha hw⟩
 | andIntro h ha hb hr wf ih =>
   obtain ⟨b,k,e⟩ := ih
   exact ⟨b+1,by simpa using k,.join e ha hb hr wf⟩
 | andElim h ha hr ih =>
   obtain ⟨b,k,e⟩ := ih
   exact ⟨b,by simp only [List.length_cons]; omega,.elim e ha hr⟩
 | cut h ha hb hr ih =>
   obtain ⟨b,k,e⟩ := ih
   exact ⟨b+1,by simpa using k,.cut e ha hb hr (resK_lines_card h _ ha)⟩

theorem emptyTransfer {F : Set (L V)} {p : List (L V)} {b : ℕ}
    (h : Priced F p b) (he : ∅ ∈ p) : ∃ q, Gen F q ∧ q.length=b ∧ ∅∈q := by
 obtain ⟨q,hq,n,tr⟩ := normalize h
 obtain ⟨r,hr,dr⟩ := tr ∅ he
 have er : r=∅ := by
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro t ht
   obtain ⟨u,hu,_⟩ := dr t ht
   exact Finset.notMem_empty _ hu
 exact ⟨q,hq,n,er ▸ hr⟩

end PEqualNP.Outside.Normal189
