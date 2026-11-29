import PEqualNP.Outside.L_meta_971

namespace PEqualNP.Outside.L_meta_971_aux
variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}
theorem partial_exits (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D)
    {pos : Fin n → ℕ × Bool} (hpos : k4_Pos n G D pos) (T J H : Finset (Fin n))
    (A : Fin n → Finset (Fin n))
    (incl : H ⊆ T) (hJ : ∀ i ∈ J, i ∈ ineligSet n D ∧ (∃ a ∈ T, G i a) ∧ ∀ f ∈ H, ∃ a ∈ A f, G i a)
    (hA : ∀ f ∈ H, (∀ a ∈ A f, ∀ b ∈ A f, ¬ G a b) ∧ T.erase f ⊆ A f ∧ ∃ a ∈ A f, G f a) :
    J.card + H.card ≤ (exitArcs n D (carrierT n D T)).card := by
  classical
  obtain ⟨hsub, hcard⟩ := k4_exits_ge hpos T J (fun i hi => ⟨(hJ i hi).1, (hJ i hi).2.1⟩)
  have hex : ∀ f ∈ H, ∃ e : ℕ × Bool, e.1 < D.length ∧ tag D e.1 = true ∧
      f ∈ supp n D (src D e) ∧ f ∉ supp n D (n + e.1) ∧ Disjoint (supp n D (src D e)) (A f) := by
    intro f hf
    obtain ⟨j, s, h1, h2, h4, h5, h6⟩ := sem_exposure hG hS hC (A f) (hA f hf).1 f (hA f hf).2.2
    exact ⟨(j, s), h1, h2, h4, h5, h6⟩
  choose! w hw using hex
  have hinj : Set.InjOn w H := by
    intro f hf g hg hfg
    by_contra hne
    exact Finset.disjoint_left.1 (hw f hf).2.2.2.2 (hfg ▸ (hw g hg).2.2.1)
      ((hA f hf).2.1 (Finset.mem_erase.2 ⟨fun h => hne h.symm, incl hg⟩))
  have hdis : Disjoint (J.image pos) (H.image w) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he1
    obtain ⟨f, hf, hfe⟩ := Finset.mem_image.1 he2
    obtain ⟨a, ha, hia⟩ := (hJ i hi).2.2 f hf
    exact Finset.disjoint_left.1 (hw f hf).2.2.2.2
      (hfe ▸ (hpos.1 i (hJ i hi).1).2.2.1 a hia) ha
  have hsub2 : H.image w ⊆ exitArcs n D (carrierT n D T) := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨h1, h2, h4, h5, h6⟩ := hw f hf
    refine k4_mem_exit.2 ⟨h1, ⟨f, Finset.mem_inter.2 ⟨h4, incl hf⟩⟩, ?_⟩
    rintro ⟨g, hg⟩
    rw [Finset.mem_inter] at hg
    have hgs : g ∈ supp n D (src D (w f)) := sem_supp_and_sub hS h1 h2 (w f).2 hg.1
    exact Finset.disjoint_left.1 h6 hgs
      ((hA f hf).2.1 (Finset.mem_erase.2 ⟨fun h => h5 (h ▸ hg.1), hg.2⟩))
  have := Finset.card_le_card (Finset.union_subset hsub hsub2)
  rw [Finset.card_union_of_disjoint hdis, hcard, Finset.card_image_of_injOn hinj] at this
  exact this


end PEqualNP.Outside.L_meta_971_aux
namespace Merge9800
open PEqualNP.Outside.L_meta_971_aux
variable {n : ℕ} {D : Dag}

theorem step (hS : Strict n D) {P : Finset (Fin n)} {x : Fin n} (hx : x∉P)
    {w : ℕ} (xw : x∈supp n D w) (pw : (supp n D w ∩ P).Nonempty) :
    (merges n D (carrierT n D P)).card < (merges n D (carrierT n D (insert x P))).card := by
  classical
  let mixed (v : ℕ) := x∈supp n D v ∧ (supp n D v ∩ P).Nonempty
  have existsMixed : ∃v,mixed v := ⟨w,xw,pw⟩
  have spec := Nat.find_spec existsMixed
  have minimal : ∀ v, v < Nat.find existsMixed → ¬mixed v := fun v hv => Nat.find_min existsMixed hv
  generalize Nat.find existsMixed = q at spec minimal
  obtain ⟨qx,qp⟩ := spec
  have qbound := sem_supp_lt qx
  have qlarge : n≤q := by
    by_contra! h
    have hinput : supp n D q = {⟨q,h⟩} := supp_input D ⟨q,h⟩
    obtain ⟨p,hp⟩ := qp
    obtain ⟨pm,pp⟩ := Finset.mem_inter.mp hp
    rw [hinput,Finset.mem_singleton] at pm qx
    exact hx ((qx.trans pm.symm).symm ▸ pp)
  obtain ⟨j,rfl⟩ : ∃j,q=n+j := ⟨q-n,by omega⟩
  have hj : j<D.length := by omega
  obtain ⟨al,bl,-⟩ := hS j hj
  obtain ⟨y,hy⟩ := qp
  obtain ⟨qy,yp⟩ := Finset.mem_inter.mp hy
  have lift {v : ℕ} (hv : v∈carrierT n D P) : v∈carrierT n D (insert x P) := by
    obtain ⟨a,ha⟩ := k4_mem_carrier.mp hv
    obtain ⟨am,ap⟩ := Finset.mem_inter.mp ha
    exact k4_mem_carrier.mpr ⟨a,Finset.mem_inter.mpr ⟨am,Finset.mem_insert_of_mem ap⟩⟩
  have sub : merges n D (carrierT n D P) ⊆ merges n D (carrierT n D (insert x P)) := by
    intro k hk
    obtain ⟨hr,out,oa,ob⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hr,lift out,lift oa,lift ob⟩
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
  intro eqm
  have consume (a b : ℕ) (ha : a<n+j) (hb : b<n+j)
      (xa : x∈supp n D a) (yb : y∈supp n D b) :
      a∈carrierT n D (insert x P) ∧ b∈carrierT n D (insert x P) ∧ a∉carrierT n D P := by
    exact ⟨k4_mem_carrier.mpr ⟨x,Finset.mem_inter.mpr ⟨xa,Finset.mem_insert_self _ _⟩⟩,
      k4_mem_carrier.mpr ⟨y,Finset.mem_inter.mpr ⟨yb,Finset.mem_insert_of_mem yp⟩⟩,
      fun hp => minimal a ha ⟨xa,k4_mem_carrier.mp hp⟩⟩
  have out : n+j ∈ carrierT n D (insert x P) := k4_mem_carrier.mpr
    ⟨x,Finset.mem_inter.mpr ⟨qx,Finset.mem_insert_self _ _⟩⟩
  have joined (aa : opA D j∈carrierT n D (insert x P)) (bb : opB D j∈carrierT n D (insert x P)) :
      opA D j∈carrierT n D P ∧ opB D j∈carrierT n D P := by
    have hk : j∈merges n D (carrierT n D (insert x P)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,out,aa,bb⟩
    rw [←eqm] at hk
    exact (Finset.mem_filter.mp hk).2.2
  cases ht : tag D j
  · rw [sem_supp_or hS hj ht,Finset.mem_union] at qx qy
    rcases qx with xa|xb <;> rcases qy with ya|yb
    · exact minimal _ al ⟨xa,y,Finset.mem_inter.mpr ⟨ya,yp⟩⟩
    · obtain ⟨a,b,na⟩ := consume _ _ al bl xa yb
      exact na (joined a b).1
    · obtain ⟨b,a,nb⟩ := consume _ _ bl al xb ya
      exact nb (joined a b).2
    · exact minimal _ bl ⟨xb,y,Finset.mem_inter.mpr ⟨yb,yp⟩⟩
  · rw [sem_supp_and hS hj ht,Finset.mem_inter] at qx qy
    exact minimal _ al ⟨qx.1,y,Finset.mem_inter.mpr ⟨qy.1,yp⟩⟩

theorem support_price (hS : Strict n D) (P : Finset (Fin n)) (w : ℕ) (h : P ⊆ supp n D w) :
    P.card ≤ (merges n D (carrierT n D P)).card+1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    have sub : P ⊆ supp n D w := fun v hv => h (Finset.mem_insert_of_mem hv)
    by_cases ne : P.Nonempty
    · obtain ⟨y,hy⟩ := ne
      have more := step hS hx (h (Finset.mem_insert_self _ _)) ⟨y,Finset.mem_inter.mpr ⟨sub hy,hy⟩⟩
      have prev := ih sub
      rw [Finset.card_insert_of_notMem hx]
      omega
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      simp [empty]
end Merge9800

namespace PEqualNP.Outside.L_meta_9792.GeneralPanel
open PEqualNP.Outside.L_meta_971_aux
variable {n : Nat} {G : Fin n → Fin n → Prop} [DecidableRel G]
def nbr (G : Fin n → Fin n → Prop) [DecidableRel G] (v : (Fin n)) := Finset.univ.filter fun i => G v i

def Data (G : Fin n → Fin n → Prop) (Z T U H : Finset (Fin n)) (A : (Fin n) → Finset (Fin n)) : Prop :=
  H ⊆ T ∧ (∀i∈Z,i∉U → (∃a∈T,G i a) ∧ ∀ f∈H,∃a∈A f,G i a) ∧
  ∀ f∈H, (∀ a∈A f,∀ b∈A f,¬G a b) ∧ T.erase f ⊆ A f ∧ ∃ a∈A f,G f a
def every (S : Finset (Fin n)) (p : Fin n → Bool) :=
  (List.finRange n).all fun i => if i ∈ S then p i else true
def someEntry (S : Finset (Fin n)) (p : Fin n → Bool) :=
  (List.finRange n).any fun i => decide (i ∈ S) && p i
theorem every_ok {S : Finset (Fin n)} {p : Fin n → Bool} (h : every S p=true)
    {i : Fin n} (mem : i ∈ S) : p i = true := by
  have z := List.all_eq_true.mp h i (by simp)
  simpa [mem] using z
theorem some_ok {S : Finset (Fin n)} {p : Fin n → Bool} (h : someEntry S p=true) :
    ∃ i∈S, p i=true := by
  obtain ⟨i,_,z⟩ := List.any_eq_true.mp h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp z
  exact ⟨i, of_decide_eq_true a,b⟩

def dataBit (G : Fin n → Fin n → Prop) [DecidableRel G] (Z T U H : Finset (Fin n))
    (A : Fin n → Finset (Fin n)) :=
  decide (H ⊆ T) && ((every Z fun i =>
    if i ∈ U then true else
      (someEntry T fun a => decide (G i a)) && every H (fun f =>
        someEntry (A f) (fun a => decide (G i a)))) &&
    every H (fun f => (every (A f) fun a => every (A f) (fun b => !decide (G a b))) &&
      (decide (T.erase f ⊆ A f) && someEntry (A f) (fun a => decide (G f a)))))

theorem dataBit_ok {G : Fin n → Fin n → Prop} [DecidableRel G] {Z T U H : Finset (Fin n)}
    {A : Fin n → Finset (Fin n)} (h : dataBit G Z T U H A=true) : Data G Z T U H A := by
  obtain ⟨sub,rest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨rows,cols⟩ := Bool.and_eq_true_iff.mp rest
  refine ⟨of_decide_eq_true sub,?_,?_⟩
  · intro i hz miss
    have q := every_ok rows hz
    simp only [miss,if_false] at q
    obtain ⟨can,visible⟩ := Bool.and_eq_true_iff.mp q
    obtain ⟨a,ha,edge⟩ := some_ok can
    refine ⟨⟨a,ha,of_decide_eq_true edge⟩,?_⟩
    intro f hf
    obtain ⟨b,hb,edge⟩ := some_ok (every_ok visible hf)
    exact ⟨b,hb,of_decide_eq_true edge⟩
  · intro f hf
    obtain ⟨ind,rest⟩ := Bool.and_eq_true_iff.mp (every_ok cols hf)
    obtain ⟨sub,occ⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨v,hv,edge⟩ := some_ok occ
    refine ⟨?_,of_decide_eq_true sub,⟨v,hv,of_decide_eq_true edge⟩⟩
    intro a ha b hb e
    have no := every_ok (every_ok ind ha) hb
    simpa [e] using no

inductive Good (G : Fin n → Fin n → Prop) [DecidableRel G] (k : ℕ) : Finset (Fin n) → Prop where
 | done (Z T U H : Finset (Fin n)) (A : (Fin n) → Finset (Fin n)) (data : Data G Z T U H A)
     (price : U.card+2*T.card ≤ k+H.card) : Good G k Z
 | pivot (Z T U H : Finset (Fin n)) (A : (Fin n) → Finset (Fin n)) (z : (Fin n)) (data : Data G Z T U H A)
     (price : U.card+2*T.card+1 ≤ k+H.card+(nbr G z ∩ T).card)
     (child : Good G k (Z.erase z)) : Good G k Z

theorem merges_mono {D : Dag} {T P : Finset (Fin n)} (h : P ⊆ T) :
    merges n D (carrierT n D P) ⊆ merges n D (carrierT n D T) := by
  have lift {w : ℕ} (hw : w∈carrierT n D P) : w∈carrierT n D T := by
    obtain ⟨v,hv⟩ := k4_mem_carrier.mp hw
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hv
    exact k4_mem_carrier.mpr ⟨v,Finset.mem_inter.mpr ⟨a,h b⟩⟩
  intro j hj
  obtain ⟨hr,out,a,b⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hr,lift out,lift a,lift b⟩

theorem charge {D : Dag} (hG : sem_Gr G) (live : StrictLive n D) (sem : sem_Comp n G D)
    {Z T U H : Finset (Fin n)} {A : (Fin n) → Finset (Fin n)} (inc : ineligSet n D ⊆ Z) (dat : Data G Z T U H A) :
    2*n-1+Bzero n D+H.card+(merges n D (carrierT n D T)).card ≤ D.length+U.card+2*T.card := by
  classical
  let I := ineligSet n D
  let E := eligSet n D
  have total : I.card+E.card=n := by
    simpa [I,ineligSet,E] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
  obtain ⟨pos,hp⟩ := k4_assigned hG live sem
  obtain ⟨b,hb⟩ := sem_exists_pureBranch hG live.1 sem
  have bal := k4_budget hG live sem b hb T
  change _+_+E.card≤_ at bal
  have ex := partial_exits hG live.1 sem hp T (I \ U) H A dat.1 (by
    intro i hi
    obtain ⟨hi,hu⟩ := Finset.mem_sdiff.mp hi
    exact ⟨hi,dat.2.1 i (inc hi) hu⟩) dat.2.2
  have ij : I ⊆ (I \ U) ∪ U := by
    intro i hi
    by_cases hu : i∈U
    · exact Finset.mem_union_right _ hu
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hu⟩)
  have si := (Finset.card_le_card ij).trans (Finset.card_union_le _ _)
  have raw := surplus_identity live
  have plus := totalSurplus_split n D
  have starts := (live.1 0 (List.length_pos_iff.mpr live.2.2)).1
  have positive : 0 < n := by omega
  omega

theorem panelBound {k : ℕ} {Z : Finset (Fin n)} {D : Dag} (hG : sem_Gr G) (live : StrictLive n D)
    (sem : sem_Comp n G D) (inc : ineligSet n D ⊆ Z) (valid : Good G k Z) : 2*n-1+Bzero n D≤D.length+k := by
  classical
  induction valid with
  | done Z T U H A dat price =>
    have c := charge hG live sem inc dat
    omega
  | pivot Z T U H A z dat price child ih =>
    by_cases hz : z∈ineligSet n D
    · have c := charge hG live sem inc dat
      obtain ⟨pos,hp⟩ := k4_assigned hG live sem
      have prop : nbr G z ∩ T ⊆ supp n D (src D (pos z)) := by
        intro a ha
        exact (hp.1 z hz).2.2.1 a (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
      have m := Merge9800.support_price live.1 (nbr G z ∩ T) (src D (pos z)) prop
      have incl := Finset.card_le_card (merges_mono (D:=D) (Finset.inter_subset_right : nbr G z ∩ T ⊆ T))
      omega
    · exact ih (fun i hi => Finset.mem_erase.mpr ⟨fun e => hz (e ▸ hi),inc hi⟩)

def mask (G : Fin n → Fin n → Prop) [DecidableRel G] (T : Finset (Fin n)) (i : Fin n) :=
  T.filter (G i)
def masks (G : Fin n → Fin n → Prop) [DecidableRel G] (T J : Finset (Fin n)) :=
  (J.image (mask G T)).filter (fun s=>2≤s.card)
def produced (n : Nat) (D : Dag) (T : Finset (Fin n)) :=
  (merges n D (carrierT n D T)).image (fun j=>supp n D (n+j) ∩ T)
theorem witnessMask {D : Dag} (strict : Strict n D)
    (B T : Finset (Fin n)) (sub : T ⊆ B) (i : Fin n) (w : Nat)
    (exactAt : ∀ a∈B,(a∈supp n D w ↔ G i a)) (large : 2 ≤ (mask G T i).card) :
    mask G T i ∈ produced n D T := by
  have eq : supp n D w ∩ T = mask G T i := by
    ext a
    simp only [Finset.mem_inter, mask, Finset.mem_filter]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨k,(exactAt a (sub k)).mp h⟩
    · rintro ⟨k,h⟩
      exact ⟨(exactAt a (sub k)).mpr h,k⟩
  obtain ⟨j,hj,hv⟩ := k4_mask_gate strict T w (eq.symm ▸ large)
  exact Finset.mem_image.mpr ⟨j,hj,hv.trans eq⟩
theorem maskZero {D : Dag} (graph : sem_Gr G) (live : StrictLive n D) (sem : sem_Comp n G D)
    (zero : Bzero n D=0) (B T J : Finset (Fin n)) (stable : ∀ a∈B,∀ b∈B,¬G a b)
    (sub : T ⊆ B) (inc : J ⊆ ineligSet n D) :
    (masks G T J).card ≤ (merges n D (carrierT n D T)).card := by
  classical
  have cover : masks G T J ⊆ produced n D T := by
    intro m mem
    obtain ⟨pair,large⟩ := Finset.mem_filter.mp mem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp pair
    obtain ⟨j,s,-,-,-,eq⟩ := sem_exact_nbhd graph live.1 sem B stable
      (sem_noempty_chain_out graph live sem zero (inc hi))
    exact witnessMask live.1 B T sub i _ eq large
  exact (Finset.card_le_card cover).trans Finset.card_image_le

theorem maskOne {D : Dag} (graph : sem_Gr G) (live : StrictLive n D) (sem : sem_Comp n G D)
    (one : Bzero n D ≤ 1) (B T J : Finset (Fin n)) (stable : ∀ a∈B,∀ b∈B,¬G a b)
    (sub : T ⊆ B) (inc : J ⊆ ineligSet n D) (allNeighbors : ∀ i∈J,∀ a,G i a → a∈B) :
    (masks G T J).card ≤ (merges n D (carrierT n D T)).card+1 := by
  classical
  have cover : ∀ a ∈ masks G T J,∀ b ∈ masks G T J,a ≠ b →
      a ∈ produced n D T ∨ b ∈ produced n D T := by
    intro a ha b hb neq
    obtain ⟨ia,la⟩ := Finset.mem_filter.mp ha
    obtain ⟨ib,lb⟩ := Finset.mem_filter.mp hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ia
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ib
    have ki : k≠i := fun e => neq (congrArg (mask G T) e.symm)
    obtain ⟨v,kv,off⟩ := graph.2.2.1 _ _ ki
    rcases sem_shared_empty graph live sem one B stable (inc hi) (inc hk)
      ⟨v,allNeighbors k hk v kv,kv,off⟩ with ⟨j,s,-,-,-,eq⟩|⟨j,s,-,-,-,eq⟩
    · exact Or.inl (witnessMask live.1 B T sub i _ eq la)
    · exact Or.inr (witnessMask live.1 B T sub k _ eq lb)
  obtain ⟨Z,-,count,pr⟩ := sem_all_but_one (masks G T J) (fun m=>m∈produced n D T) cover
  have l : Z.card ≤ (produced n D T).card := Finset.card_le_card pr
  have h : (produced n D T).card ≤ (merges n D (carrierT n D T)).card := Finset.card_image_le
  omega


end PEqualNP.Outside.L_meta_9792.GeneralPanel
namespace Geometry9792
set_option maxHeartbeats 0
set_option maxRecDepth 20000
abbrev V := Fin 24
abbrev R := Fin 30
abbrev L := Fin 11
abbrev J := Fin 4
def adj : Array Nat := #[0xa08000,0x410000,0x822000,0x46000,0x8c000,0x11a000,0x234000,0x468000,0x8d0000,0x1a0000,0x340000,0x682000,0xd04000,0x82c,0x1058,0xb1,0x162,0x2c4,0x588,0xb10,0x1620,0xc41,0x1882,0x1105]

def G (u v : V) := ((adj[u.val]?).getD 0).testBit v.val = true
instance (u v : V) : Decidable (G u v) := by unfold G; infer_instance
def left (u : V) := u.val < 13
instance (v : V) : Decidable (left v) := by unfold left; infer_instance

structure Valid (f : V → V) : Prop where
  inj : Function.Injective f
  side : ∀ v, left (f v) ↔ left v
  adj : ∀ u v, G (f u) (f v) ↔ G u v

theorem validId : Valid id := ⟨fun _ _ h => h,fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
theorem validComp {f g : V → V} (hf : Valid f) (hg : Valid g) : Valid (g ∘ f) :=
  ⟨hg.inj.comp hf.inj,fun v => (hg.side (f v)).trans (hf.side v),
   fun u v => (hg.adj (f u) (f v)).trans (hf.adj u v)⟩
def generators : Array Nat := #[0x9,0x1,0x2,0x0,0x4,0x8,0x5,0xb,0x6,0x3,0xa,0xc,0x7,0x17,0xf,0x13,0x10,0xd,0x15,0xe,0x12,0x14,0x16,0x11,0x4,0x1,0x3,0xa,0x9,0x8,0x5,0xb,0x6,0x2,0x0,0x7,0xc,0x12,0x14,0x13,0x10,0xd,0x15,0x11,0x17,0xf,0x16,0xe,0x9,0x1,0xa,0x3,0x4,0x8,0x6,0xb,0x5,0x0,0x2,0x7,0xc,0x12,0xe,0x13,0x10,0x15,0xd,0xf,0x17,0x11,0x16,0x14,0x9,0x1,0x2,0x3,0x4,0xb,0xc,0x8,0x7,0x0,0xa,0x5,0x6,0xd,0xe,0x13,0x16,0x17,0x12,0xf,0x15,0x14,0x10,0x11]

def generator (j : J) (i : V) : V := Fin.ofNat 24 ((generators[j.val*24+i.val]?).getD 0)
theorem genInj : ∀ j : J, ∀ u v : V, generator j u = generator j v → u=v := by decide +kernel
theorem genSide : ∀ j : J, ∀ v : V, left (generator j v) ↔ left v := by decide +kernel
theorem genAdj : ∀ j : J, ∀ u v : V, G (generator j u) (generator j v) ↔ G u v := by decide +kernel
theorem genValid (j : J) : Valid (generator j) :=
  ⟨fun _ _ h => genInj j _ _ h,genSide j,genAdj j⟩

def walk : List J → (V → V)
  | [] => id
  | j::js => generator j ∘ walk js
theorem walkValid (w : List J) : Valid (walk w) := by
  induction w with
  | nil => exact validId
  | cons j js ih => exact validComp ih (genValid j)
def paths : Array (List J) := #[[1, 2, 0, 1],[1, 1, 0, 0],[1, 1, 2],[0, 0],[1],[2, 1, 2],[0, 1],[1, 0, 2],[0, 0, 1, 0],[3],[0, 0],[1, 2, 0, 1],[],[1, 1, 2],[1, 2, 0, 1],[1, 0, 0],[1, 0, 1, 0, 0],[3],[1, 0, 2],[1, 0, 1, 3],[3],[1, 0],[],[],[0, 1, 0],[],[2, 1, 0],[1, 0, 1, 0, 0],[3],[1, 0, 0],[2, 0, 1],[3],[3, 1, 1, 2, 0],[1, 1, 2],[0, 1, 0],[1, 1, 2],[1, 1, 2],[],[2, 1],[1, 1, 2],[0, 1, 0, 3],[0, 1, 0],[0, 3, 1, 0],[1, 1, 2],[0, 1, 0],[0, 1, 0],[0, 1, 0],[0, 0],[],[0, 0],[1, 0],[1, 0, 1, 3],[0, 1, 0],[0, 1, 0, 3],[0, 0],[1, 2, 0, 1],[1, 1, 0, 0],[1, 1, 2],[0, 0],[1],[2, 1, 2],[0, 1],[1, 0, 2],[0, 0, 1, 0],[0, 0],[0, 0],[1, 2, 0, 1],[],[1, 1, 2],[1, 2, 0, 1],[1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 2],[0, 1, 0],[1, 2, 0, 1],[1, 0],[],[],[0, 0],[],[2, 1, 0, 1],[1, 0, 1, 0, 0],[2],[1, 0, 2],[0, 0, 1, 0],[],[1, 0, 1, 0, 0],[1, 1, 2],[0, 0],[1, 1, 2],[1, 1, 2],[1, 1, 2],[2, 1],[1, 1, 2],[0, 0],[2, 1],[0, 0],[0, 0],[],[],[],[1, 1, 2],[],[2, 1, 2],[1, 0, 3, 1],[1, 0, 1, 3],[1, 1, 2],[3, 0],[1, 0],[],[],[],[1, 0],[],[0, 0],[1, 0],[1, 0, 1, 3],[1, 0, 1, 3],[3, 0],[1, 0],[1, 1, 2],[0],[],[],[],[1, 0],[2, 0],[0, 1, 2],[1],[1, 1, 2],[2, 1],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 1, 0, 0],[0, 0],[0, 0],[2, 0, 1, 0],[2, 0, 1, 0],[2, 0, 1, 0],[1, 0, 1, 0, 0],[2, 0, 1, 0],[0, 1],[2, 0],[2],[2],[1, 0],[2, 1, 2],[1, 0, 1, 0, 0],[1, 0],[1, 0],[1, 0],[1, 0],[2, 1, 2],[1, 0, 1, 0, 0],[2, 1, 2],[0, 0],[1, 0, 1, 0, 0],[2, 1, 2],[1, 0, 1, 0, 0],[1, 0],[1, 0],[1, 0],[1, 0],[2, 1, 2],[1, 0, 1, 0, 0],[2, 1, 2],[0, 0],[1, 0, 1, 0, 0],[2, 1, 0, 1],[2, 1, 0, 1],[1, 0],[2, 1, 0, 1],[2, 1, 0, 1],[1, 0, 1, 0, 0],[2, 1, 0, 1],[1, 0, 1, 0, 0],[0, 0],[2, 1, 0, 1],[1, 0],[1, 1, 2],[1, 0],[1, 1, 2],[1, 1, 2],[1, 1, 2],[2, 1, 2],[1, 1, 2],[0, 0],[2, 1, 2],[1, 0],[1, 0],[2],[0, 0],[2],[2, 1, 2],[2, 1, 2],[2],[2],[3],[2, 1, 2],[3],[3],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 1, 0, 0],[0, 0],[2, 1, 2],[0, 0],[2, 1, 2],[2, 1, 2],[2, 1, 2],[2, 1, 2],[2, 1, 2],[0, 0],[2, 1, 2],[0, 0],[0, 0],[2, 1, 2],[0, 0],[2, 1, 2],[2, 1, 2],[2, 1, 2],[2, 1, 2],[2, 1, 2],[0, 0],[2, 1, 2],[0, 0],[0, 0],[1, 2, 0, 1],[1, 1, 0, 0],[1, 1, 2],[0, 0],[1],[2, 1, 2],[0, 1],[1, 0, 2],[0, 0, 1, 0],[0, 0],[0, 0],[1, 2, 0, 1],[],[0, 0],[1, 2, 0, 1],[1, 0, 0],[1, 0, 1, 0, 0],[2, 1, 0, 1],[2, 1, 2],[1, 2, 0, 1],[1, 2, 0, 1],[1, 0],[],[],[0, 0],[],[2, 1, 0, 1],[1, 0, 1, 0, 0],[2, 1, 0, 1],[1, 0, 1, 0, 0],[0, 0],[],[0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 1, 0, 0],[0, 0],[2, 1, 0, 1],[2, 1, 0, 1],[1, 0],[2, 1, 0, 1],[2, 1, 0, 1],[1, 0, 1, 0, 0],[2, 1, 0, 1],[1, 0, 1, 0, 0],[0, 0],[2, 1, 0, 1],[1, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 1, 0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0]]
def action (k : Nat) := walk ((paths[k]?).getD [])
theorem actionValid (k : Nat) : Valid (action k) := walkValid _
noncomputable def perm (k : Nat) : V ≃ V :=
  Equiv.ofBijective (action k) ⟨(actionValid k).inj,Finite.injective_iff_surjective.mp (actionValid k).inj⟩
def zoneData : Array Nat := #[0x1fff,0x37d3,0x6783,0xb742,0xe702,0x11e9d,0x13691,0x16681,0x1b600,0x2b502,0x2e502,0x39c08,0x46203,0x5ca04,0x69802,0x79800,0xa6403,0xbb400,0xcb042,0x1e6003,0x2eb002,0x2fb000,0x41061d,0x412611,0x416601,0x456201,0x4b6401,0x5f6001,0xbee002,0xffe000]

def switches : Array Nat := #[0x1,0x1,0x1,0x5,0x1,0x1,0x1,0x1,0x1,0x5,0x1,0x1,0x2,0x3,0x6,0x2,0x2,0x3,0x3,0x3,0x6,0x2,0x2,0x2,0x4,0x7,0x4,0xc,0x4,0x9,0x9,0x7,0x4,0x3,0x4,0x3,0x8,0x9,0x9,0x9,0xe,0x9,0xb,0x4,0x4,0x4,0x4,0x1a,0xa,0x13,0x13,0x14,0xa,0xd,0x10,0x6,0x6,0x6,0x5,0x6,0x6,0x6,0x6,0x6,0x16,0x6,0x6,0x7,0x8,0x6,0x7,0x7,0xb,0x8,0xb,0x17,0x7,0x7,0x7,0x1a,0x7,0x1a,0x19,0xd,0x11,0x11,0x18,0xd,0x8,0x1a,0x8,0x8,0x11,0x11,0x11,0x1d,0x11,0x1a,0x1a,0x9,0xa,0x9,0x11,0x9,0x14,0xa,0x14,0x12,0x11,0x13,0xa,0xa,0xa,0x1b,0xa,0x1c,0x13,0x14,0x14,0x11,0x13,0x11,0x11,0xb,0xb,0xb,0xf,0xd,0x11,0x11,0x1a,0xd,0xc,0xc,0x13,0x19,0x13,0xc,0x13,0x13,0x13,0x19,0x13,0x1b,0xd,0xd,0xd,0x15,0xd,0x1b,0x11,0x1a,0x1a,0x11,0x14,0x14,0xe,0xf,0xe,0xe,0x14,0x14,0x14,0x1d,0x14,0x15,0x15,0xf,0xf,0xf,0xf,0x15,0x15,0x15,0x1d,0x15,0x10,0x10,0x13,0x1a,0x10,0x13,0x10,0x13,0x1c,0x1a,0x13,0x11,0x1b,0x11,0x11,0x11,0x15,0x11,0x1d,0x15,0x1b,0x1b,0x12,0x1c,0x12,0x15,0x14,0x12,0x12,0x14,0x14,0x15,0x14,0x13,0x13,0x1c,0x1b,0x13,0x13,0x13,0x13,0x1c,0x1b,0x1c,0x14,0x1c,0x14,0x15,0x14,0x14,0x14,0x1c,0x14,0x1d,0x1c,0x15,0x1d,0x15,0x15,0x15,0x15,0x15,0x1d,0x15,0x1d,0x1d,0x17,0x17,0x17,0x16,0x17,0x17,0x17,0x17,0x17,0x16,0x17,0x17,0x18,0x1a,0x17,0x18,0x18,0x1a,0x1a,0x1a,0x17,0x18,0x18,0x18,0x1a,0x18,0x1a,0x19,0x1a,0x1b,0x1b,0x18,0x1a,0x19,0x19,0x1b,0x19,0x1b,0x19,0x1b,0x1b,0x1b,0x19,0x1b,0x1a,0x1a,0x1b,0x1a,0x1a,0x1b,0x1a,0x1b,0x1d,0x1a,0x1b,0x1b,0x1b,0x1d,0x1b,0x1b,0x1b,0x1b,0x1b,0x1d,0x1b,0x1d,0x1c,0x1c,0x1c,0x1d,0x1c,0x1c,0x1c,0x1c,0x1c,0x1d,0x1c,0x1d,0x1d,0x1d,0x1d,0x1d,0x1d,0x1d,0x1d,0x1d,0x1d,0x1d]

def members (m : Nat) : Finset V := Finset.univ.filter fun x=>m.testBit x.val
def zone (r : R) : Finset V := members ((zoneData[r.val]?).getD 0)
def line (x : L) : V := ⟨13+x.val,by omega⟩
def label (r : R) (x : L) := r.val*11+x.val
def nextR (r : R) (x : L) : R := Fin.ofNat 30 ((switches[label r x]?).getD 0)
def stored (r : R) (v : V) : Bool := ((zoneData[r.val]?).getD 0).testBit v.val
theorem memZone (r : R) (v : V) : v ∈ zone r ↔ stored r v = true := by simp [zone,members,stored]

def transOK (r : R) (x : L) (v : V) : Bool :=
  !(v == line x || (stored r v && !(decide (left v) && decide (G v (line x))))) ||
    stored (nextR r x) (action (label r x) v)
theorem tr0 : ∀ x : L,∀ v : V,transOK 0 x v=true := by decide +kernel
theorem tr1 : ∀ x : L,∀ v : V,transOK 1 x v=true := by decide +kernel
theorem tr2 : ∀ x : L,∀ v : V,transOK 2 x v=true := by decide +kernel
theorem tr3 : ∀ x : L,∀ v : V,transOK 3 x v=true := by decide +kernel
theorem tr4 : ∀ x : L,∀ v : V,transOK 4 x v=true := by decide +kernel
theorem tr5 : ∀ x : L,∀ v : V,transOK 5 x v=true := by decide +kernel
theorem tr6 : ∀ x : L,∀ v : V,transOK 6 x v=true := by decide +kernel
theorem tr7 : ∀ x : L,∀ v : V,transOK 7 x v=true := by decide +kernel
theorem tr8 : ∀ x : L,∀ v : V,transOK 8 x v=true := by decide +kernel
theorem tr9 : ∀ x : L,∀ v : V,transOK 9 x v=true := by decide +kernel
theorem tr10 : ∀ x : L,∀ v : V,transOK 10 x v=true := by decide +kernel
theorem tr11 : ∀ x : L,∀ v : V,transOK 11 x v=true := by decide +kernel
theorem tr12 : ∀ x : L,∀ v : V,transOK 12 x v=true := by decide +kernel
theorem tr13 : ∀ x : L,∀ v : V,transOK 13 x v=true := by decide +kernel
theorem tr14 : ∀ x : L,∀ v : V,transOK 14 x v=true := by decide +kernel
theorem tr15 : ∀ x : L,∀ v : V,transOK 15 x v=true := by decide +kernel
theorem tr16 : ∀ x : L,∀ v : V,transOK 16 x v=true := by decide +kernel
theorem tr17 : ∀ x : L,∀ v : V,transOK 17 x v=true := by decide +kernel
theorem tr18 : ∀ x : L,∀ v : V,transOK 18 x v=true := by decide +kernel
theorem tr19 : ∀ x : L,∀ v : V,transOK 19 x v=true := by decide +kernel
theorem tr20 : ∀ x : L,∀ v : V,transOK 20 x v=true := by decide +kernel
theorem tr21 : ∀ x : L,∀ v : V,transOK 21 x v=true := by decide +kernel
theorem tr22 : ∀ x : L,∀ v : V,transOK 22 x v=true := by decide +kernel
theorem tr23 : ∀ x : L,∀ v : V,transOK 23 x v=true := by decide +kernel
theorem tr24 : ∀ x : L,∀ v : V,transOK 24 x v=true := by decide +kernel
theorem tr25 : ∀ x : L,∀ v : V,transOK 25 x v=true := by decide +kernel
theorem tr26 : ∀ x : L,∀ v : V,transOK 26 x v=true := by decide +kernel
theorem tr27 : ∀ x : L,∀ v : V,transOK 27 x v=true := by decide +kernel
theorem tr28 : ∀ x : L,∀ v : V,transOK 28 x v=true := by decide +kernel
theorem tr29 : ∀ x : L,∀ v : V,transOK 29 x v=true := by decide +kernel
theorem transitions (r : R) (x : L) (v : V) :
    v = line x ∨ (v ∈ zone r ∧ ¬ (left v ∧ G v (line x))) →
    action (label r x) v ∈ zone (nextR r x) := by
  intro h
  have ok : transOK r x v = true := by
    fin_cases r <;> first
      | exact tr0 x v
      | exact tr1 x v
      | exact tr2 x v
      | exact tr3 x v
      | exact tr4 x v
      | exact tr5 x v
      | exact tr6 x v
      | exact tr7 x v
      | exact tr8 x v
      | exact tr9 x v
      | exact tr10 x v
      | exact tr11 x v
      | exact tr12 x v
      | exact tr13 x v
      | exact tr14 x v
      | exact tr15 x v
      | exact tr16 x v
      | exact tr17 x v
      | exact tr18 x v
      | exact tr19 x v
      | exact tr20 x v
      | exact tr21 x v
      | exact tr22 x v
      | exact tr23 x v
      | exact tr24 x v
      | exact tr25 x v
      | exact tr26 x v
      | exact tr27 x v
      | exact tr28 x v
      | exact tr29 x v
  apply (memZone _ _).mpr
  have premise : (v == line x || (stored r v && !(decide (left v) && decide (G v (line x))))) = true := by
    rcases h with h | ⟨h,h2⟩
    · simp [h]
    · by_cases hl : left v
      · have hg : ¬G v (line x) := fun g => h2 ⟨hl,g⟩
        simp [(memZone r v).mp h,hl,hg]
      · simp [(memZone r v).mp h,hl]
  simpa only [transOK,premise,Bool.not_true,Bool.false_or] using ok

theorem starts : ∀ v : V, left v → stored 0 v = true := by decide +kernel
def Envelope (I : Finset V) := ∃ r : R, ∃ e : V ≃ V, Valid e ∧ ∀ v∈I,e v∈zone r
theorem build (P Q : Finset V) (pts : ∀v∈P,left v) (ls : ∀v∈Q,¬left v)
    (none : ∀a∈P,∀b∈Q,¬G a b) : Envelope (P ∪ Q) := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨0,Equiv.refl V,validId,?_⟩
    intro v hv
    exact (memZone _ _).mpr (starts v (pts v (by simpa using hv)))
  | @insert w Q hw ih =>
    obtain ⟨r,e,good,env⟩ := ih (fun v hv => ls v (Finset.mem_insert_of_mem hv))
      (fun a ha b hb => none a ha b (Finset.mem_insert_of_mem hb))
    have right : ¬left (e w) := fun hl => ls w (Finset.mem_insert_self _ _) ((good.side _).mp hl)
    have low : 13≤(e w).val := by simpa [left] using right
    let l : L := ⟨(e w).val-13,by have := (e w).isLt; omega⟩
    have el : e w = line l := Fin.ext (by dsimp [line,l]; omega)
    let k := label r l
    refine ⟨nextR r l,e.trans (perm k), @validComp (fun x => e x) (action k) good (actionValid k),?_⟩
    intro v hv
    change action (label r l) (e v) ∈ zone (nextR r l)
    apply transitions
    rcases Finset.mem_union.mp hv with pv | qv
    · right
      refine ⟨env v (Finset.mem_union_left _ pv),?_⟩
      rintro ⟨_,a⟩
      exact none v pv w (Finset.mem_insert_self _ _) ((good.adj v w).mp (by simpa only [el] using a))
    · rcases Finset.mem_insert.mp qv with h | q
      · subst v
        exact Or.inl el
      · exact Or.inr ⟨env v (Finset.mem_union_right _ q),fun hh =>
          ls v (Finset.mem_insert_of_mem q) ((good.side v).mp hh.1)⟩

theorem envelope {I : Finset V} (ind : ∀i∈I,∀j∈I,¬G i j) : Envelope I := by
  classical
  let P := I.filter left
  let Q := I.filter fun v => ¬left v
  have union : P∪Q=I := by ext i; simp [P,Q]; tauto
  rw [←union]
  exact build P Q (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ h _ h' => ind _ (Finset.mem_filter.mp h).1 _ (Finset.mem_filter.mp h').1)

end Geometry9792
namespace Budget9792
open Geometry9792 PEqualNP.Outside.L_meta_971_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def nbr (v : V) := Finset.univ.filter fun i => G v i

def Data (Z T U H : Finset V) (A : V → Finset V) : Prop :=
  H ⊆ T ∧ (∀i∈Z,i∉U → (∃a∈T,G i a) ∧ ∀ f∈H,∃a∈A f,G i a) ∧
  ∀ f∈H, (∀ a∈A f,∀ b∈A f,¬G a b) ∧ T.erase f ⊆ A f ∧ ∃ a∈A f,G f a
def every (S : Finset V) (f : V → Bool) : Bool :=
  (List.finRange 24).all fun i => if i∈S then f i else true
def someIn (S : Finset V) (f : V → Bool) : Bool :=
  (List.finRange 24).any fun i => decide (i∈S) && f i
theorem every_true (S : Finset V) (f : V → Bool) :
    every S f=true ↔ ∀i∈S,f i=true := by
  simp [every,List.all_eq_true]
  constructor
  · intro h i hi
    exact (h i).resolve_left (fun h => h hi)
  · intro h i
    by_cases hi : i∈S
    · exact Or.inr (h i hi)
    · exact Or.inl hi
theorem someIn_true (S : Finset V) (f : V → Bool) :
    someIn S f=true ↔ ∃i∈S,f i=true := by
  simp [someIn,List.any_eq_true]

def verifies (Z T U H : Finset V) (A : V → Finset V) : Bool :=
  every H (fun f => decide (f∈T)) &&
  (every Z (fun i => if i∈U then true else
    someIn T (fun a => decide (G i a)) &&
    every H (fun f => someIn (A f) (fun a => decide (G i a)))) &&
   every H (fun f => every (A f) (fun a => every (A f) (fun b => !(decide (G a b)))) &&
     (every (T.erase f) (fun a => decide (a∈A f)) && someIn (A f) (fun a => decide (G f a)))))

theorem verifies_sound {Z T U H : Finset V} {A : V → Finset V} (h : verifies Z T U H A = true) :
    Data Z T U H A := by
  simp only [verifies,Bool.and_eq_true,every_true,someIn_true] at h
  obtain ⟨sub,cover,expose⟩ := h
  refine ⟨fun i hi => of_decide_eq_true (sub i hi),?_,?_⟩
  · intro i hi hu
    have h0 := cover i hi
    simp only [hu,if_false,Bool.and_eq_true,every_true,someIn_true,decide_eq_true_eq] at h0
    exact h0
  · intro f hf
    have h0 := expose f hf
    simp at h0
    refine ⟨h0.1,?_,h0.2.2⟩
    intro j hj
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    exact h0.2.1 j ne mem

inductive Good (k : ℕ) : Finset V → Prop where
 | done (Z T U H : Finset V) (A : V → Finset V) (data : Data Z T U H A)
     (price : U.card+2*T.card ≤ k+H.card) : Good k Z
 | pivot (Z T U H : Finset V) (A : V → Finset V) (z : V) (data : Data Z T U H A)
     (price : U.card+2*T.card+1 ≤ k+H.card+(nbr z ∩ T).card)
     (child : Good k (Z.erase z)) : Good k Z

theorem merges_mono {D : Dag} {T P : Finset V} (h : P ⊆ T) :
    merges 24 D (carrierT 24 D P) ⊆ merges 24 D (carrierT 24 D T) := by
  have lift {w : ℕ} (hw : w∈carrierT 24 D P) : w∈carrierT 24 D T := by
    obtain ⟨v,hv⟩ := k4_mem_carrier.mp hw
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hv
    exact k4_mem_carrier.mpr ⟨v,Finset.mem_inter.mpr ⟨a,h b⟩⟩
  intro j hj
  obtain ⟨hr,out,a,b⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hr,lift out,lift a,lift b⟩

theorem charge {D : Dag} (hG : sem_Gr G) (live : StrictLive 24 D) (sem : sem_Comp 24 G D)
    {Z T U H : Finset V} {A : V → Finset V} (inc : ineligSet 24 D ⊆ Z) (dat : Data Z T U H A) :
    47+Bzero 24 D+H.card+(merges 24 D (carrierT 24 D T)).card ≤ D.length+U.card+2*T.card := by
  classical
  let I := ineligSet 24 D
  let E := eligSet 24 D
  have total : I.card+E.card=24 := by
    simpa [I,ineligSet,E] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
  obtain ⟨pos,hp⟩ := k4_assigned hG live sem
  obtain ⟨b,hb⟩ := sem_exists_pureBranch hG live.1 sem
  have bal := k4_budget hG live sem b hb T
  change _+_+E.card≤_ at bal
  have ex := partial_exits hG live.1 sem hp T (I \ U) H A dat.1 (by
    intro i hi
    obtain ⟨hi,hu⟩ := Finset.mem_sdiff.mp hi
    exact ⟨hi,dat.2.1 i (inc hi) hu⟩) dat.2.2
  have ij : I ⊆ (I \ U) ∪ U := by
    intro i hi
    by_cases hu : i∈U
    · exact Finset.mem_union_right _ hu
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hu⟩)
  have si := (Finset.card_le_card ij).trans (Finset.card_union_le _ _)
  have raw := surplus_identity live
  have plus := totalSurplus_split 24 D
  omega

theorem panelBound {k : ℕ} {Z : Finset V} {D : Dag} (hG : sem_Gr G) (live : StrictLive 24 D)
    (sem : sem_Comp 24 G D) (inc : ineligSet 24 D ⊆ Z) (valid : Good k Z) : 47+Bzero 24 D≤D.length+k := by
  classical
  induction valid with
  | done Z T U H A dat price =>
    have c := charge hG live sem inc dat
    omega
  | pivot Z T U H A z dat price child ih =>
    by_cases hz : z∈ineligSet 24 D
    · have c := charge hG live sem inc dat
      obtain ⟨pos,hp⟩ := k4_assigned hG live sem
      have prop : nbr z ∩ T ⊆ supp 24 D (src D (pos z)) := by
        intro a ha
        exact (hp.1 z hz).2.2.1 a (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
      have m := Merge9800.support_price live.1 (nbr z ∩ T) (src D (pos z)) prop
      have incl := Finset.card_le_card (merges_mono (D:=D) (Finset.inter_subset_right : nbr z ∩ T ⊆ T))
      omega
    · exact ih (fun i hi => Finset.mem_erase.mpr ⟨fun e => hz (e ▸ hi),inc hi⟩)
def zdata : Array Nat := #[0xa702,0x14681,0x1b600,0x2c502,0x39408,0x46203,0x58a04,0x69802,0x79800,0xc9042,0x454201,0xe702,0x16681,0x2b502,0x2e502,0x39c08,0x5ca04,0xa6403,0xbb400,0xcb042,0x1e4003,0x1e6002,0x2e3002,0x410615,0x412611,0x416601,0x456201,0x496401,0x5a6001,0xbc6000,0x168f,0x3783,0x6783,0xb742,0x11e15,0x13691,0x1e6003,0x2eb002,0x2fb000,0x41061d,0x4b6401,0x5e6001,0x9e6002,0xbe6000,0x169f,0x37c3,0x11e95,0x5f6001,0xbe6002,0xbee000,0x1e9f,0x37d3,0x11e9d,0xbee002,0xfee000,0x1f9f,0xffe000,0x1fdf,0x1fff]
def tdata : Array Nat := #[0x20,0x40,0x100000,0x10,0x20,0x8,0x20,0x400000,0x80,0x10,0x8,0x18,0x28,0x800004,0xc,0x600000,0x18,0x200008,0x20,0x28,0x208,0x208,0x800,0x28000,0x200020,0x200008,0x28,0x800,0x800,0x100,0x60000,0x140000,0x40008,0x10020,0x180000,0x8020,0x2c,0x81,0x60,0x46000,0x44,0x88,0x104,0x44,0xc000,0x30000,0x28000,0x60,0x840,0xa0,0x482000,0x8c000,0x46000,0xa1,0x1880,0x8c0000,0x160,0x234000,0x11a000]
def udata : Array Nat := #[0x702,0x681,0x1a000,0x20502,0x21408,0x203,0x40a04,0x68000,0x11800,0x41042,0x410201,0x702,0x681,0x8402,0x8502,0x38008,0x10a04,0xa0002,0xa1400,0x81042,0x3,0x2,0x61002,0x410400,0x400210,0x410200,0x400201,0x14401,0x124001,0x306000,0x1003,0x2003,0x203,0x1600,0x10005,0x1600,0x80003,0x83002,0xc1000,0x410201,0x480401,0x180001,0x104002,0x1c0000,0x606,0x3401,0x11c00,0x4c0001,0x940002,0xa84000,0x401,0x2402,0x10201,0x84002,0x0,0x2,0x400000,0x0,0x0]
def hdata : Array Nat := #[0x20,0x40,0x100000,0x10,0x20,0x0,0x20,0x400000,0x80,0x10,0x8,0x18,0x28,0x800004,0xc,0x600000,0x18,0x200008,0x20,0x28,0x8,0x0,0x800,0x28000,0x200020,0x200008,0x20,0x800,0x800,0x100,0x60000,0x140000,0x40008,0x10020,0x180000,0x8020,0x24,0x81,0x60,0x46000,0x44,0x80,0x100,0x40,0xc000,0x30000,0x28000,0x60,0x840,0xa0,0x82000,0x8c000,0x46000,0xa0,0x0,0x0,0x0,0x10000,0x0]
def adata : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x11e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x21d3b,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x64823,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x814ef,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x16681,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x40077d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4fa7,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x41a77,0x814ef,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x41a77,0x0,0x9f4e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x800efa,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x14e85,0x0,0x0,0x800efa,0x41a77,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x440275,0x2043a6,0x0,0x0,0x0,0x0,0x37d3,0x814ef,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x241236,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10894e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1009df,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4fa7,0x0,0x11e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x40077d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x224122,0x0,0x8b442,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x20930e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x840a72,0x0,0x0,0x0,0x0,0x0,0x241236,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10894e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x9f4e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2013be,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2013be,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc3043,0x122113,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11880c,0x0,0x64823,0x0,0x0,0x0,0x0,0x0,0x0,0x41a77,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11880c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x444225,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x106183,0xc4027,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x9f4e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x224122,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x800efa,0x0,0x0,0x9f4e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x800efa,0x0,0x0,0x0,0x0,0x0,0x0,0x40077d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1009df,0x4fa7,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x64823,0x4b242,0x0,0x0,0x0,0x106183,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x800efa,0x0,0x0,0x0,0x2013be,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x9f4e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10a142,0x224122,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x460031,0x9940c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x224122,0x0,0x8b442,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x9f4e,0x2013be,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11e9d,0x0,0x0,0x0,0x0,0x40077d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11e9d,0x0,0x40077d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4a4421,0x0,0x0,0x0,0x0,0x0,0x426501,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x38800e,0x2c4026,0x0,0x0,0x0,0x14c806,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xe4023,0x1c2043,0x0,0x0,0x0,0x126103,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11e9d,0x0,0x40077d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xee4020,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def zset (i : Nat) := members ((zdata[i]?).getD 0)
def tset (i : Nat) := members ((tdata[i]?).getD 0)
def uset (i : Nat) := members ((udata[i]?).getD 0)
def hset (i : Nat) := members ((hdata[i]?).getD 0)
def aset (i : Nat) (f : V) := members ((adata[i*24+f.val]?).getD 0)
theorem nd0 : Data (zset 0) (tset 0) (uset 0) (hset 0) (aset 0) := verifies_sound (by decide +kernel)
theorem ng0 : Good 5 (zset 0) := .done _ _ _ _ _ nd0 (by decide +kernel)
theorem nd1 : Data (zset 1) (tset 1) (uset 1) (hset 1) (aset 1) := verifies_sound (by decide +kernel)
theorem ng1 : Good 5 (zset 1) := .done _ _ _ _ _ nd1 (by decide +kernel)
theorem nd2 : Data (zset 2) (tset 2) (uset 2) (hset 2) (aset 2) := verifies_sound (by decide +kernel)
theorem ng2 : Good 5 (zset 2) := .done _ _ _ _ _ nd2 (by decide +kernel)
theorem nd3 : Data (zset 3) (tset 3) (uset 3) (hset 3) (aset 3) := verifies_sound (by decide +kernel)
theorem ng3 : Good 5 (zset 3) := .done _ _ _ _ _ nd3 (by decide +kernel)
theorem nd4 : Data (zset 4) (tset 4) (uset 4) (hset 4) (aset 4) := verifies_sound (by decide +kernel)
theorem ng4 : Good 5 (zset 4) := .done _ _ _ _ _ nd4 (by decide +kernel)
theorem nd5 : Data (zset 5) (tset 5) (uset 5) (hset 5) (aset 5) := verifies_sound (by decide +kernel)
theorem ng5 : Good 5 (zset 5) := .done _ _ _ _ _ nd5 (by decide +kernel)
theorem nd6 : Data (zset 6) (tset 6) (uset 6) (hset 6) (aset 6) := verifies_sound (by decide +kernel)
theorem ng6 : Good 5 (zset 6) := .done _ _ _ _ _ nd6 (by decide +kernel)
theorem nd7 : Data (zset 7) (tset 7) (uset 7) (hset 7) (aset 7) := verifies_sound (by decide +kernel)
theorem ng7 : Good 5 (zset 7) := .done _ _ _ _ _ nd7 (by decide +kernel)
theorem nd8 : Data (zset 8) (tset 8) (uset 8) (hset 8) (aset 8) := verifies_sound (by decide +kernel)
theorem ng8 : Good 5 (zset 8) := .done _ _ _ _ _ nd8 (by decide +kernel)
theorem nd9 : Data (zset 9) (tset 9) (uset 9) (hset 9) (aset 9) := verifies_sound (by decide +kernel)
theorem ng9 : Good 5 (zset 9) := .done _ _ _ _ _ nd9 (by decide +kernel)
theorem nd10 : Data (zset 10) (tset 10) (uset 10) (hset 10) (aset 10) := verifies_sound (by decide +kernel)
theorem ng10 : Good 5 (zset 10) := .done _ _ _ _ _ nd10 (by decide +kernel)
theorem nd11 : Data (zset 11) (tset 11) (uset 11) (hset 11) (aset 11) := verifies_sound (by decide +kernel)
theorem ng11 : Good 5 (zset 11) := by
  have eq : (zset 11).erase 14=zset 0 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 nd11 (by decide +kernel) (eq.symm ▸ ng0)
theorem nd12 : Data (zset 12) (tset 12) (uset 12) (hset 12) (aset 12) := verifies_sound (by decide +kernel)
theorem ng12 : Good 5 (zset 12) := by
  have eq : (zset 12).erase 13=zset 1 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd12 (by decide +kernel) (eq.symm ▸ ng1)
theorem nd13 : Data (zset 13) (tset 13) (uset 13) (hset 13) (aset 13) := verifies_sound (by decide +kernel)
theorem ng13 : Good 5 (zset 13) := .done _ _ _ _ _ nd13 (by decide +kernel)
theorem nd14 : Data (zset 14) (tset 14) (uset 14) (hset 14) (aset 14) := verifies_sound (by decide +kernel)
theorem ng14 : Good 5 (zset 14) := by
  have eq : (zset 14).erase 13=zset 3 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd14 (by decide +kernel) (eq.symm ▸ ng3)
theorem nd15 : Data (zset 15) (tset 15) (uset 15) (hset 15) (aset 15) := verifies_sound (by decide +kernel)
theorem ng15 : Good 5 (zset 15) := by
  have eq : (zset 15).erase 11=zset 4 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 nd15 (by decide +kernel) (eq.symm ▸ ng4)
theorem nd16 : Data (zset 16) (tset 16) (uset 16) (hset 16) (aset 16) := verifies_sound (by decide +kernel)
theorem ng16 : Good 5 (zset 16) := by
  have eq : (zset 16).erase 14=zset 6 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 nd16 (by decide +kernel) (eq.symm ▸ ng6)
theorem nd17 : Data (zset 17) (tset 17) (uset 17) (hset 17) (aset 17) := verifies_sound (by decide +kernel)
theorem ng17 : Good 5 (zset 17) := .done _ _ _ _ _ nd17 (by decide +kernel)
theorem nd18 : Data (zset 18) (tset 18) (uset 18) (hset 18) (aset 18) := verifies_sound (by decide +kernel)
theorem ng18 : Good 5 (zset 18) := .done _ _ _ _ _ nd18 (by decide +kernel)
theorem nd19 : Data (zset 19) (tset 19) (uset 19) (hset 19) (aset 19) := verifies_sound (by decide +kernel)
theorem ng19 : Good 5 (zset 19) := by
  have eq : (zset 19).erase 13=zset 9 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd19 (by decide +kernel) (eq.symm ▸ ng9)
theorem nd20 : Data (zset 20) (tset 20) (uset 20) (hset 20) (aset 20) := verifies_sound (by decide +kernel)
theorem ng20 : Good 5 (zset 20) := .done _ _ _ _ _ nd20 (by decide +kernel)
theorem nd21 : Data (zset 21) (tset 21) (uset 21) (hset 21) (aset 21) := verifies_sound (by decide +kernel)
theorem ng21 : Good 5 (zset 21) := .done _ _ _ _ _ nd21 (by decide +kernel)
theorem nd22 : Data (zset 22) (tset 22) (uset 22) (hset 22) (aset 22) := verifies_sound (by decide +kernel)
theorem ng22 : Good 5 (zset 22) := .done _ _ _ _ _ nd22 (by decide +kernel)
theorem nd23 : Data (zset 23) (tset 23) (uset 23) (hset 23) (aset 23) := verifies_sound (by decide +kernel)
theorem ng23 : Good 5 (zset 23) := .done _ _ _ _ _ nd23 (by decide +kernel)
theorem nd24 : Data (zset 24) (tset 24) (uset 24) (hset 24) (aset 24) := verifies_sound (by decide +kernel)
theorem ng24 : Good 5 (zset 24) := .done _ _ _ _ _ nd24 (by decide +kernel)
theorem nd25 : Data (zset 25) (tset 25) (uset 25) (hset 25) (aset 25) := verifies_sound (by decide +kernel)
theorem ng25 : Good 5 (zset 25) := .done _ _ _ _ _ nd25 (by decide +kernel)
theorem nd26 : Data (zset 26) (tset 26) (uset 26) (hset 26) (aset 26) := verifies_sound (by decide +kernel)
theorem ng26 : Good 5 (zset 26) := by
  have eq : (zset 26).erase 13=zset 10 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd26 (by decide +kernel) (eq.symm ▸ ng10)
theorem nd27 : Data (zset 27) (tset 27) (uset 27) (hset 27) (aset 27) := verifies_sound (by decide +kernel)
theorem ng27 : Good 5 (zset 27) := .done _ _ _ _ _ nd27 (by decide +kernel)
theorem nd28 : Data (zset 28) (tset 28) (uset 28) (hset 28) (aset 28) := verifies_sound (by decide +kernel)
theorem ng28 : Good 5 (zset 28) := .done _ _ _ _ _ nd28 (by decide +kernel)
theorem nd29 : Data (zset 29) (tset 29) (uset 29) (hset 29) (aset 29) := verifies_sound (by decide +kernel)
theorem ng29 : Good 5 (zset 29) := .done _ _ _ _ _ nd29 (by decide +kernel)
theorem nd30 : Data (zset 30) (tset 30) (uset 30) (hset 30) (aset 30) := verifies_sound (by decide +kernel)
theorem ng30 : Good 5 (zset 30) := .done _ _ _ _ _ nd30 (by decide +kernel)
theorem nd31 : Data (zset 31) (tset 31) (uset 31) (hset 31) (aset 31) := verifies_sound (by decide +kernel)
theorem ng31 : Good 5 (zset 31) := .done _ _ _ _ _ nd31 (by decide +kernel)
theorem nd32 : Data (zset 32) (tset 32) (uset 32) (hset 32) (aset 32) := verifies_sound (by decide +kernel)
theorem ng32 : Good 5 (zset 32) := .done _ _ _ _ _ nd32 (by decide +kernel)
theorem nd33 : Data (zset 33) (tset 33) (uset 33) (hset 33) (aset 33) := verifies_sound (by decide +kernel)
theorem ng33 : Good 5 (zset 33) := .done _ _ _ _ _ nd33 (by decide +kernel)
theorem nd34 : Data (zset 34) (tset 34) (uset 34) (hset 34) (aset 34) := verifies_sound (by decide +kernel)
theorem ng34 : Good 5 (zset 34) := .done _ _ _ _ _ nd34 (by decide +kernel)
theorem nd35 : Data (zset 35) (tset 35) (uset 35) (hset 35) (aset 35) := verifies_sound (by decide +kernel)
theorem ng35 : Good 5 (zset 35) := .done _ _ _ _ _ nd35 (by decide +kernel)
theorem nd36 : Data (zset 36) (tset 36) (uset 36) (hset 36) (aset 36) := verifies_sound (by decide +kernel)
theorem ng36 : Good 5 (zset 36) := by
  have eq : (zset 36).erase 13=zset 20 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd36 (by decide +kernel) (eq.symm ▸ ng20)
theorem nd37 : Data (zset 37) (tset 37) (uset 37) (hset 37) (aset 37) := verifies_sound (by decide +kernel)
theorem ng37 : Good 5 (zset 37) := by
  have eq : (zset 37).erase 15=zset 22 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 nd37 (by decide +kernel) (eq.symm ▸ ng22)
theorem nd38 : Data (zset 38) (tset 38) (uset 38) (hset 38) (aset 38) := verifies_sound (by decide +kernel)
theorem ng38 : Good 5 (zset 38) := .done _ _ _ _ _ nd38 (by decide +kernel)
theorem nd39 : Data (zset 39) (tset 39) (uset 39) (hset 39) (aset 39) := verifies_sound (by decide +kernel)
theorem ng39 : Good 5 (zset 39) := by
  have eq : (zset 39).erase 3=zset 23 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 nd39 (by decide +kernel) (eq.symm ▸ ng23)
theorem nd40 : Data (zset 40) (tset 40) (uset 40) (hset 40) (aset 40) := verifies_sound (by decide +kernel)
theorem ng40 : Good 5 (zset 40) := by
  have eq : (zset 40).erase 17=zset 27 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 nd40 (by decide +kernel) (eq.symm ▸ ng27)
theorem nd41 : Data (zset 41) (tset 41) (uset 41) (hset 41) (aset 41) := verifies_sound (by decide +kernel)
theorem ng41 : Good 5 (zset 41) := by
  have eq : (zset 41).erase 18=zset 28 := by decide +kernel
  exact .pivot _ _ _ _ _ 18 nd41 (by decide +kernel) (eq.symm ▸ ng28)
theorem nd42 : Data (zset 42) (tset 42) (uset 42) (hset 42) (aset 42) := verifies_sound (by decide +kernel)
theorem ng42 : Good 5 (zset 42) := by
  have eq : (zset 42).erase 23=zset 21 := by decide +kernel
  exact .pivot _ _ _ _ _ 23 nd42 (by decide +kernel) (eq.symm ▸ ng21)
theorem nd43 : Data (zset 43) (tset 43) (uset 43) (hset 43) (aset 43) := verifies_sound (by decide +kernel)
theorem ng43 : Good 5 (zset 43) := by
  have eq : (zset 43).erase 17=zset 29 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 nd43 (by decide +kernel) (eq.symm ▸ ng29)
theorem nd44 : Data (zset 44) (tset 44) (uset 44) (hset 44) (aset 44) := verifies_sound (by decide +kernel)
theorem ng44 : Good 5 (zset 44) := by
  have eq : (zset 44).erase 4=zset 30 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 nd44 (by decide +kernel) (eq.symm ▸ ng30)
theorem nd45 : Data (zset 45) (tset 45) (uset 45) (hset 45) (aset 45) := verifies_sound (by decide +kernel)
theorem ng45 : Good 5 (zset 45) := by
  have eq : (zset 45).erase 6=zset 31 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 nd45 (by decide +kernel) (eq.symm ▸ ng31)
theorem nd46 : Data (zset 46) (tset 46) (uset 46) (hset 46) (aset 46) := verifies_sound (by decide +kernel)
theorem ng46 : Good 5 (zset 46) := by
  have eq : (zset 46).erase 7=zset 34 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 nd46 (by decide +kernel) (eq.symm ▸ ng34)
theorem nd47 : Data (zset 47) (tset 47) (uset 47) (hset 47) (aset 47) := verifies_sound (by decide +kernel)
theorem ng47 : Good 5 (zset 47) := by
  have eq : (zset 47).erase 16=zset 41 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 nd47 (by decide +kernel) (eq.symm ▸ ng41)
theorem nd48 : Data (zset 48) (tset 48) (uset 48) (hset 48) (aset 48) := verifies_sound (by decide +kernel)
theorem ng48 : Good 5 (zset 48) := by
  have eq : (zset 48).erase 21=zset 42 := by decide +kernel
  exact .pivot _ _ _ _ _ 21 nd48 (by decide +kernel) (eq.symm ▸ ng42)
theorem nd49 : Data (zset 49) (tset 49) (uset 49) (hset 49) (aset 49) := verifies_sound (by decide +kernel)
theorem ng49 : Good 5 (zset 49) := by
  have eq : (zset 49).erase 15=zset 43 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 nd49 (by decide +kernel) (eq.symm ▸ ng43)
theorem nd50 : Data (zset 50) (tset 50) (uset 50) (hset 50) (aset 50) := verifies_sound (by decide +kernel)
theorem ng50 : Good 5 (zset 50) := by
  have eq : (zset 50).erase 11=zset 44 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 nd50 (by decide +kernel) (eq.symm ▸ ng44)
theorem nd51 : Data (zset 51) (tset 51) (uset 51) (hset 51) (aset 51) := verifies_sound (by decide +kernel)
theorem ng51 : Good 5 (zset 51) := by
  have eq : (zset 51).erase 4=zset 45 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 nd51 (by decide +kernel) (eq.symm ▸ ng45)
theorem nd52 : Data (zset 52) (tset 52) (uset 52) (hset 52) (aset 52) := verifies_sound (by decide +kernel)
theorem ng52 : Good 5 (zset 52) := by
  have eq : (zset 52).erase 3=zset 46 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 nd52 (by decide +kernel) (eq.symm ▸ ng46)
theorem nd53 : Data (zset 53) (tset 53) (uset 53) (hset 53) (aset 53) := verifies_sound (by decide +kernel)
theorem ng53 : Good 5 (zset 53) := by
  have eq : (zset 53).erase 15=zset 48 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 nd53 (by decide +kernel) (eq.symm ▸ ng48)
theorem nd54 : Data (zset 54) (tset 54) (uset 54) (hset 54) (aset 54) := verifies_sound (by decide +kernel)
theorem ng54 : Good 5 (zset 54) := by
  have eq : (zset 54).erase 22=zset 49 := by decide +kernel
  exact .pivot _ _ _ _ _ 22 nd54 (by decide +kernel) (eq.symm ▸ ng49)
theorem nd55 : Data (zset 55) (tset 55) (uset 55) (hset 55) (aset 55) := verifies_sound (by decide +kernel)
theorem ng55 : Good 5 (zset 55) := by
  have eq : (zset 55).erase 8=zset 50 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 nd55 (by decide +kernel) (eq.symm ▸ ng50)
theorem nd56 : Data (zset 56) (tset 56) (uset 56) (hset 56) (aset 56) := verifies_sound (by decide +kernel)
theorem ng56 : Good 5 (zset 56) := by
  have eq : (zset 56).erase 16=zset 54 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 nd56 (by decide +kernel) (eq.symm ▸ ng54)
theorem nd57 : Data (zset 57) (tset 57) (uset 57) (hset 57) (aset 57) := verifies_sound (by decide +kernel)
theorem ng57 : Good 5 (zset 57) := by
  have eq : (zset 57).erase 6=zset 55 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 nd57 (by decide +kernel) (eq.symm ▸ ng55)
theorem nd58 : Data (zset 58) (tset 58) (uset 58) (hset 58) (aset 58) := verifies_sound (by decide +kernel)
theorem ng58 : Good 5 (zset 58) := by
  have eq : (zset 58).erase 5=zset 57 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 nd58 (by decide +kernel) (eq.symm ▸ ng57)
theorem allPanels (r : R) : Good 5 (zone r) := by
  fin_cases r
  · have e : zone 0 = zset 58 := by decide +kernel
    exact e.symm ▸ ng58
  · have e : zone 1 = zset 51 := by decide +kernel
    exact e.symm ▸ ng51
  · have e : zone 2 = zset 32 := by decide +kernel
    exact e.symm ▸ ng32
  · have e : zone 3 = zset 33 := by decide +kernel
    exact e.symm ▸ ng33
  · have e : zone 4 = zset 11 := by decide +kernel
    exact e.symm ▸ ng11
  · have e : zone 5 = zset 52 := by decide +kernel
    exact e.symm ▸ ng52
  · have e : zone 6 = zset 35 := by decide +kernel
    exact e.symm ▸ ng35
  · have e : zone 7 = zset 12 := by decide +kernel
    exact e.symm ▸ ng12
  · have e : zone 8 = zset 2 := by decide +kernel
    exact e.symm ▸ ng2
  · have e : zone 9 = zset 13 := by decide +kernel
    exact e.symm ▸ ng13
  · have e : zone 10 = zset 14 := by decide +kernel
    exact e.symm ▸ ng14
  · have e : zone 11 = zset 15 := by decide +kernel
    exact e.symm ▸ ng15
  · have e : zone 12 = zset 5 := by decide +kernel
    exact e.symm ▸ ng5
  · have e : zone 13 = zset 16 := by decide +kernel
    exact e.symm ▸ ng16
  · have e : zone 14 = zset 7 := by decide +kernel
    exact e.symm ▸ ng7
  · have e : zone 15 = zset 8 := by decide +kernel
    exact e.symm ▸ ng8
  · have e : zone 16 = zset 17 := by decide +kernel
    exact e.symm ▸ ng17
  · have e : zone 17 = zset 18 := by decide +kernel
    exact e.symm ▸ ng18
  · have e : zone 18 = zset 19 := by decide +kernel
    exact e.symm ▸ ng19
  · have e : zone 19 = zset 36 := by decide +kernel
    exact e.symm ▸ ng36
  · have e : zone 20 = zset 37 := by decide +kernel
    exact e.symm ▸ ng37
  · have e : zone 21 = zset 38 := by decide +kernel
    exact e.symm ▸ ng38
  · have e : zone 22 = zset 39 := by decide +kernel
    exact e.symm ▸ ng39
  · have e : zone 23 = zset 24 := by decide +kernel
    exact e.symm ▸ ng24
  · have e : zone 24 = zset 25 := by decide +kernel
    exact e.symm ▸ ng25
  · have e : zone 25 = zset 26 := by decide +kernel
    exact e.symm ▸ ng26
  · have e : zone 26 = zset 40 := by decide +kernel
    exact e.symm ▸ ng40
  · have e : zone 27 = zset 47 := by decide +kernel
    exact e.symm ▸ ng47
  · have e : zone 28 = zset 53 := by decide +kernel
    exact e.symm ▸ ng53
  · have e : zone 29 = zset 56 := by decide +kernel
    exact e.symm ▸ ng56
theorem core (hG : sem_Gr G) {D : Dag} (h : StrictLive 24 D) (hc : sem_Comp 24 G D)
    (ind : ∀ i∈ineligSet 24 D, ∀ j∈ineligSet 24 D, ¬G i j) : 42+Bzero 24 D≤D.length := by
  classical
  obtain ⟨r,e,valid,sub⟩ := envelope ind
  have hrel : sem_Comp 24 G (relabel e D) := by
    intro x
    rw [relabel_out e h.1 h.2.2 x, hc]
    unfold sem_Edge
    constructor
    · rintro ⟨u,v,huv,hu,hv⟩
      exact ⟨e u,e v,(valid.adj u v).mpr huv,hu,hv⟩
    · rintro ⟨u,v,huv,hu,hv⟩
      exact ⟨e.symm u,e.symm v,(valid.adj _ _).mp (by simpa using huv),
        by simpa using hu,by simpa using hv⟩
  have inc : ineligSet 24 (relabel e D) ⊆ zone r := by
    rw [relabel_ineligSet e h.1]
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact sub i hi
  have result := panelBound hG (relabel_strictLive e h) hrel inc (allPanels r)
  rw [relabel_length,relabel_Bzero e h.1] at result
  omega
def listed : List (Nat × Nat) := [(0, 15), (0, 21), (0, 23), (1, 16), (1, 22), (2, 13), (2, 17), (2, 23), (3, 13), (3, 14), (3, 18), (4, 14), (4, 15), (4, 19), (5, 13), (5, 15), (5, 16), (5, 20), (6, 14), (6, 16), (6, 17), (6, 21), (7, 15), (7, 17), (7, 18), (7, 22), (8, 16), (8, 18), (8, 19), (8, 23), (9, 17), (9, 19), (9, 20), (10, 18), (10, 20), (10, 21), (11, 13), (11, 19), (11, 21), (11, 22), (12, 14), (12, 20), (12, 22), (12, 23)]
theorem shown : ∀ u v : V, G u v ↔ ((u.val,v.val)∈listed ∨ (v.val,u.val)∈listed) := by decide +kernel
theorem regular : sem_Gr G := by
  unfold sem_Gr
  decide +kernel
end Budget9792
namespace Root9792
open PEqualNP.Outside.L_meta_971_aux Geometry9792 PEqualNP.Outside.L_meta_9792.GeneralPanel
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
abbrev adj := Geometry9792.G
namespace Ex8191d0
def z : Finset V := ({0,1,2,3,4,5,6,7,8,9,10,11,12})
def t : Finset V := ({13,14,17,18,19,20})
def u : Finset V := ({0,1})
def h : Finset V := (∅)
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex8191d0

namespace Ex4261405d0
def z : Finset V := ({0,2,3,4,9,10,16,22})
def t : Finset V := ({13,14,17,19})
def u : Finset V := ({0,10,16,22})
def h : Finset V := ({13,14,17,19})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,5,10,14,17,19}) else if f.val=14 then ({0,1,10,12,13,17,19}) else if f.val=17 then ({0,1,7,10,13,14,19}) else if f.val=19 then ({0,1,8,10,13,14,17}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261405d0

namespace Ex4261404d0
def z : Finset V := ({2,3,4,9,10,16,22})
def t : Finset V := ({13,14,17,19})
def u : Finset V := ({10,16,22})
def h : Finset V := ({13,14,17,19})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,5,10,14,17,19}) else if f.val=14 then ({0,1,10,12,13,17,19}) else if f.val=17 then ({0,1,7,10,13,14,19}) else if f.val=19 then ({0,1,8,10,13,14,17}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261404d0

namespace Ex4261396d0
def z : Finset V := ({2,4,9,10,16,22})
def t : Finset V := ({17,19})
def u : Finset V := ({10,16,22})
def h : Finset V := ({17,19})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=17 then ({0,1,6,7,10,12,13,19}) else if f.val=19 then ({0,1,5,8,10,11,14,17}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261396d0

namespace Ex4260892d0
def z : Finset V := ({2,3,4,10,16,22})
def t : Finset V := ({13,14})
def u : Finset V := ({10,16,22})
def h : Finset V := ({13,14})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,5,8,10,11,14,17}) else if f.val=14 then ({1,6,8,9,10,12,13,15}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260892d0

namespace Ex4261401d0
def z : Finset V := ({0,3,4,9,10,16,22})
def t : Finset V := ({14,18,19,20})
def u : Finset V := ({0,16,22})
def h : Finset V := ({14,18,19,20})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=14 then ({0,1,2,6,18,19,20}) else if f.val=18 then ({0,1,2,7,14,19,20}) else if f.val=19 then ({0,1,2,11,14,18,20}) else if f.val=20 then ({0,1,2,5,14,18,19}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261401d0

namespace Ex4261385d0
def z : Finset V := ({0,3,9,10,16,22})
def t : Finset V := ({18,20})
def u : Finset V := ({0,16,22})
def h : Finset V := ({18,20})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=18 then ({0,1,4,6,7,8,13,20}) else if f.val=20 then ({0,1,4,5,11,12,17,18}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261385d0

namespace Ex4260377d0
def z : Finset V := ({0,3,4,9,16,22})
def t : Finset V := ({14,15})
def u : Finset V := ({9,16,22})
def h : Finset V := ({14,15})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=14 then ({1,6,8,9,10,12,13,15}) else if f.val=15 then ({1,2,5,7,8,9,14,21}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260377d0

namespace Ex4261397d0
def z : Finset V := ({0,2,4,9,10,16,22})
def t : Finset V := ({15,19,20,21})
def u : Finset V := ({2,16,22})
def h : Finset V := ({15,19,20,21})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=15 then ({1,2,3,7,19,20,21}) else if f.val=19 then ({1,2,3,8,15,20,21}) else if f.val=20 then ({1,2,3,12,15,19,21}) else if f.val=21 then ({1,2,3,6,15,19,20}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261397d0

namespace Ex4260885d0
def z : Finset V := ({0,2,4,10,16,22})
def t : Finset V := ({15,21})
def u : Finset V := ({2,16,22})
def h : Finset V := ({15,21})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=15 then ({1,2,5,7,8,9,14,21}) else if f.val=21 then ({1,2,6,9,11,12,15,18}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260885d0

namespace Ex4261389d0
def z : Finset V := ({0,2,3,9,10,16,22})
def t : Finset V := ({13,17,18,20})
def u : Finset V := ({0,16,22})
def h : Finset V := ({13,17,18,20})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,4,11,17,18,20}) else if f.val=17 then ({0,1,4,6,13,18,20}) else if f.val=18 then ({0,1,4,8,13,17,20}) else if f.val=20 then ({0,1,4,12,13,17,18}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261389d0

namespace Ex4260365d0
def z : Finset V := ({0,2,3,9,16,22})
def t : Finset V := ({13,17})
def u : Finset V := ({0,16,22})
def h : Finset V := ({13,17})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,5,8,10,11,14,17}) else if f.val=17 then ({0,1,6,7,10,12,13,19}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260365d0

namespace Ex4260893d0
def z : Finset V := ({0,2,3,4,10,16,22})
def t : Finset V := ({14,15,18,21})
def u : Finset V := ({2,16,22})
def h : Finset V := ({14,15,18,21})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=14 then ({1,2,9,12,15,18,21}) else if f.val=15 then ({1,2,5,9,14,18,21}) else if f.val=18 then ({1,2,8,9,14,15,21}) else if f.val=21 then ({1,2,9,11,14,15,18}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260893d0

namespace Ex4260381d0
def z : Finset V := ({0,2,3,4,9,16,22})
def t : Finset V := ({13,14,17,19})
def u : Finset V := ({0,16,22})
def h : Finset V := ({13,14,17,19})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,5,10,14,17,19}) else if f.val=14 then ({0,1,10,12,13,17,19}) else if f.val=17 then ({0,1,7,10,13,14,19}) else if f.val=19 then ({0,1,8,10,13,14,17}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260381d0

namespace Ex16769024d0
def z : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def t : Finset V := ({5,6,7,8,11,12})
def u : Finset V := (∅)
def h : Finset V := (∅)
def shore : Finset V := ({0,1,2,3,4,5,6,7,8,9,10,11,12})
def exposure (f : V) : Finset V := ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 46+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 46 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex16769024d0

def Exceptional (I : Finset V) := I=members 287235 ∨ I=members 4260361 ∨ I=members 4260884
def Safe (Z : Finset V) := ∀ (D : Dag),StrictLive 24 D → sem_Comp 24 G D → Bzero 24 D=0 →
  D.length≤42 → ineligSet 24 D ⊆ Z → Exceptional (ineligSet 24 D)

theorem plain {Z : Finset V} (g : Good G 4 Z) : Safe Z := by
  intro D live sem _ small sub
  have bill := panelBound Budget9792.regular live sem sub g
  omega
theorem branch {Z : Finset V} (here : ∀ (D : Dag),StrictLive 24 D → sem_Comp 24 G D →
    Bzero 24 D=0 → D.length≤42 → ineligSet 24 D=Z → Exceptional (ineligSet 24 D))
    (kids : ∀ v∈Z,Safe (Z.erase v)) : Safe Z := by
  classical
  intro D live sem zero small sub
  by_cases same : ineligSet 24 D=Z
  · exact here D live sem zero small same
  · obtain ⟨v,mem,absent⟩ : ∃v∈Z,v∉ineligSet 24 D := by
      by_contra! all
      exact same (Finset.Subset.antisymm sub all)
    exact kids v mem D live sem zero small (fun i hi=>Finset.mem_erase.mpr ⟨fun e=>absent (e ▸ hi),sub hi⟩)
theorem g0 : Good G 4 (members 5782) := by
  have dat : Data G (members 5782) (members 1179648) (members 18) (members 1179648) (fun i : V=>if i.val=17 then members 1089858 else if i.val=20 then members 411683 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g1 : Good G 4 (members 5790) := by
  have dat : Data G (members 5790) (members 278528) (members 518) (members 278528) (fun i : V=>if i.val=14 then members 1345606 else if i.val=18 then members 1100038 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 5790).erase 3=members 5782 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g0)
theorem g2 : Good G 4 (members 7838) := by
  have dat : Data G (members 7838) (members 4726784) (members 1024) (members 532480) (fun i : V=>if i.val=13 then members 4867105 else if i.val=19 then members 4351233 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7838).erase 11=members 5790 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 dat (by decide +kernel) (eq.symm ▸ g1)
theorem g3 : Good G 4 (members 8094) := by
  have dat : Data G (members 8094) (members 9175040) (members 2) (members 8388608) (fun i : V=>if i.val=23 then members 933923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8094).erase 8=members 7838 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 dat (by decide +kernel) (eq.symm ▸ g2)
theorem g4 : Good G 4 (members 8158) := by
  have dat : Data G (members 8158) (members 2310144) (members 0) (members 2162688) (fun i : V=>if i.val=16 then members 15613984 else if i.val=21 then members 6250497 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8158).erase 6=members 8094 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 dat (by decide +kernel) (eq.symm ▸ g3)
theorem g5 : Good G 4 (members 8190) := by
  have dat : Data G (members 8190) (members 1155072) (members 0) (members 32768) (fun i : V=>if i.val=15 then members 6250497 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8190).erase 5=members 8158 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 dat (by decide +kernel) (eq.symm ▸ g4)
theorem g6 : Good G 4 (members 7701) := by
  have dat : Data G (members 7701) (members 1572864) (members 5) (members 1572864) (fun i : V=>if i.val=19 then members 1073539 else if i.val=20 then members 802855 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g7 : Good G 4 (members 7829) := by
  have dat : Data G (members 7829) (members 163840) (members 7168) (members 163840) (fun i : V=>if i.val=15 then members 2244898 else if i.val=17 then members 570434 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7829).erase 7=members 7701 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 dat (by decide +kernel) (eq.symm ▸ g6)
theorem g8 : Good G 4 (members 7837) := by
  have dat : Data G (members 7837) (members 286720) (members 513) (members 286720) (fun i : V=>if i.val=13 then members 933923 else if i.val=14 then members 1843267 else if i.val=18 then members 1204483 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7837).erase 3=members 7829 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g7)
theorem g9 : Good G 4 (members 8093) := by
  have dat : Data G (members 8093) (members 9175040) (members 0) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8093).erase 8=members 7837 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 dat (by decide +kernel) (eq.symm ▸ g8)
theorem g10 : Good G 4 (members 8157) := by
  have dat : Data G (members 8157) (members 2310144) (members 0) (members 65536) (fun i : V=>if i.val=16 then members 11419682 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8157).erase 6=members 8093 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 dat (by decide +kernel) (eq.symm ▸ g9)
theorem g11 : Good G 4 (members 8189) := by
  have dat : Data G (members 8189) (members 1155072) (members 0) (members 65536) (fun i : V=>if i.val=16 then members 12509186 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8189).erase 5=members 8157 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 dat (by decide +kernel) (eq.symm ▸ g10)
theorem g12 : Good G 4 (members 1819) := by
  have dat : Data G (members 1819) (members 786432) (members 3) (members 786432) (fun i : V=>if i.val=18 then members 1581251 else if i.val=19 then members 411683 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g13 : Good G 4 (members 1851) := by
  have dat : Data G (members 1851) (members 98304) (members 1544) (members 98304) (fun i : V=>if i.val=15 then members 2179716 else if i.val=16 then members 4489796 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 1851).erase 5=members 1819 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 dat (by decide +kernel) (eq.symm ▸ g12)
theorem g14 : Good G 4 (members 5947) := by
  have dat : Data G (members 5947) (members 9453568) (members 2) (members 8404992) (fun i : V=>if i.val=14 then members 9734210 else if i.val=23 then members 1361926 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 5947).erase 12=members 1851 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 dat (by decide +kernel) (eq.symm ▸ g13)
theorem g15 : Good G 4 (members 7995) := by
  have dat : Data G (members 7995) (members 2629632) (members 4098) (members 2105344) (fun i : V=>if i.val=13 then members 2920454 else if i.val=21 then members 831554 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7995).erase 11=members 5947 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 dat (by decide +kernel) (eq.symm ▸ g14)
theorem g16 : Good G 4 (members 8123) := by
  have dat : Data G (members 8123) (members 4620288) (members 0) (members 131072) (fun i : V=>if i.val=17 then members 6062148 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8123).erase 7=members 7995 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 dat (by decide +kernel) (eq.symm ▸ g15)
theorem g17 : Good G 4 (members 8187) := by
  have dat : Data G (members 8187) (members 2310144) (members 0) (members 131072) (fun i : V=>if i.val=17 then members 8241156 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8187).erase 6=members 8123 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 dat (by decide +kernel) (eq.symm ▸ g16)
theorem g18 : Good G 4 (members 5910) := by
  have dat : Data G (members 5910) (members 1572864) (members 6) (members 1572864) (fun i : V=>if i.val=19 then members 1132677 else if i.val=20 then members 802855 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g19 : Good G 4 (members 6038) := by
  have dat : Data G (members 6038) (members 393216) (members 4114) (members 393216) (fun i : V=>if i.val=17 then members 798787 else if i.val=18 then members 1247257 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 6038).erase 7=members 5910 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 dat (by decide +kernel) (eq.symm ▸ g18)
theorem g20 : Good G 4 (members 6039) := by
  have dat : Data G (members 6039) (members 10518528) (members 514) (members 2129920) (fun i : V=>if i.val=15 then members 10764834 else if i.val=21 then members 8686146 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 6039).erase 0=members 6038 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 dat (by decide +kernel) (eq.symm ▸ g19)
theorem g21 : Good G 4 (members 8087) := by
  have dat : Data G (members 8087) (members 6815744) (members 4) (members 2097152) (fun i : V=>if i.val=21 then members 5800012 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8087).erase 11=members 6039 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 dat (by decide +kernel) (eq.symm ▸ g20)
theorem g22 : Good G 4 (members 8151) := by
  have dat : Data G (members 8151) (members 2310144) (members 0) (members 81920) (fun i : V=>if i.val=14 then members 16482312 else if i.val=16 then members 15613984 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8151).erase 6=members 8087 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 dat (by decide +kernel) (eq.symm ▸ g21)
theorem g23 : Good G 4 (members 8183) := by
  have dat : Data G (members 8183) (members 1155072) (members 0) (members 8192) (fun i : V=>if i.val=13 then members 16482312 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8183).erase 5=members 8151 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 dat (by decide +kernel) (eq.symm ▸ g22)
theorem g24 : Good G 4 (members 1807) := by
  have dat : Data G (members 1807) (members 8650752) (members 514) (members 8650752) (fun i : V=>if i.val=18 then members 9445586 else if i.val=23 then members 307778 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g25 : Good G 4 (members 1871) := by
  have dat : Data G (members 1871) (members 196608) (members 1033) (members 196608) (fun i : V=>if i.val=16 then members 4587569 else if i.val=17 then members 603265 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 1871).erase 6=members 1807 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 dat (by decide +kernel) (eq.symm ▸ g24)
theorem g26 : Good G 4 (members 5967) := by
  have dat : Data G (members 5967) (members 9453568) (members 2) (members 1064960) (fun i : V=>if i.val=14 then members 9832466 else if i.val=20 then members 8800290 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 5967).erase 12=members 1871 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 dat (by decide +kernel) (eq.symm ▸ g25)
theorem g27 : Good G 4 (members 8015) := by
  have dat : Data G (members 8015) (members 2629632) (members 4098) (members 532480) (fun i : V=>if i.val=13 then members 3018786 else if i.val=19 then members 2502674 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8015).erase 11=members 5967 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 dat (by decide +kernel) (eq.symm ▸ g26)
theorem g28 : Good G 4 (members 8143) := by
  have dat : Data G (members 8143) (members 4620288) (members 0) (members 32768) (fun i : V=>if i.val=15 then members 15073328 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8143).erase 7=members 8015 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 dat (by decide +kernel) (eq.symm ▸ g27)
theorem g29 : Good G 4 (members 8175) := by
  have dat : Data G (members 8175) (members 1155072) (members 0) (members 32768) (fun i : V=>if i.val=15 then members 16195600 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8175).erase 5=members 8143 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 dat (by decide +kernel) (eq.symm ▸ g28)
theorem g30 : Good G 4 (members 5647) := by
  have dat : Data G (members 5647) (members 9437184) (members 10) (members 9437184) (fun i : V=>if i.val=20 then members 8783922 else if i.val=23 then members 1089858 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g31 : Good G 4 (members 5775) := by
  have dat : Data G (members 5775) (members 393216) (members 4099) (members 393216) (fun i : V=>if i.val=17 then members 798787 else if i.val=18 then members 1188115 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 5775).erase 7=members 5647 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 dat (by decide +kernel) (eq.symm ▸ g30)
theorem g32 : Good G 4 (members 5791) := by
  have dat : Data G (members 5791) (members 573440) (members 1030) (members 573440) (fun i : V=>if i.val=14 then members 1867846 else if i.val=15 then members 2900006 else if i.val=19 then members 183554 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 5791).erase 4=members 5775 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 dat (by decide +kernel) (eq.symm ▸ g31)
theorem g33 : Good G 4 (members 7839) := by
  have dat : Data G (members 7839) (members 4726784) (members 1025) (members 532480) (fun i : V=>if i.val=13 then members 4867105 else if i.val=19 then members 4351233 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7839).erase 11=members 5791 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 dat (by decide +kernel) (eq.symm ▸ g32)
theorem g34 : Good G 4 (members 8095) := by
  have dat : Data G (members 8095) (members 9240576) (members 0) (members 65536) (fun i : V=>if i.val=16 then members 13369440 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8095).erase 8=members 7839 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 dat (by decide +kernel) (eq.symm ▸ g33)
theorem g35 : Good G 4 (members 8159) := by
  have dat : Data G (members 8159) (members 2310144) (members 0) (members 65536) (fun i : V=>if i.val=16 then members 15613984 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8159).erase 6=members 8095 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 dat (by decide +kernel) (eq.symm ▸ g34)
theorem g36 : Good G 4 (members 8127) := by
  have dat : Data G (members 8127) (members 1155072) (members 0) (members 65536) (fun i : V=>if i.val=16 then members 14458944 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8127).erase 5=members 8095 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 dat (by decide +kernel) (eq.symm ▸ g34)
theorem g37 : Good G 4 (members 7191) := by
  have dat : Data G (members 7191) (members 6291456) (members 20) (members 6291456) (fun i : V=>if i.val=21 then members 4489796 else if i.val=22 then members 2179716 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g38 : Good G 4 (members 7703) := by
  have dat : Data G (members 7703) (members 1572864) (members 7) (members 1572864) (fun i : V=>if i.val=19 then members 1073539 else if i.val=20 then members 802855 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7703).erase 9=members 7191 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 dat (by decide +kernel) (eq.symm ▸ g37)
theorem g39 : Good G 4 (members 7711) := by
  have dat : Data G (members 7711) (members 286720) (members 515) (members 286720) (fun i : V=>if i.val=13 then members 933923 else if i.val=14 then members 1843267 else if i.val=18 then members 1073539 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7711).erase 3=members 7703 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g38)
theorem g40 : Good G 4 (members 7967) := by
  have dat : Data G (members 7967) (members 9175040) (members 2) (members 262144) (fun i : V=>if i.val=18 then members 9969858 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7967).erase 8=members 7711 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 dat (by decide +kernel) (eq.symm ▸ g39)
theorem g41 : Good G 4 (members 8031) := by
  have dat : Data G (members 8031) (members 2310144) (members 0) (members 196608) (fun i : V=>if i.val=16 then members 15613984 else if i.val=17 then members 12148864 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8031).erase 6=members 7967 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 dat (by decide +kernel) (eq.symm ▸ g40)
theorem g42 : Good G 4 (members 8063) := by
  have dat : Data G (members 8063) (members 1155072) (members 0) (members 32768) (fun i : V=>if i.val=15 then members 12148864 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8063).erase 5=members 8031 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 dat (by decide +kernel) (eq.symm ▸ g41)
theorem g43 : Good G 4 (members 7903) := by
  have dat : Data G (members 7903) (members 2310144) (members 0) (members 65536) (fun i : V=>if i.val=16 then members 6439200 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7903).erase 6=members 7839 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 dat (by decide +kernel) (eq.symm ▸ g33)
theorem g44 : Good G 4 (members 7935) := by
  have dat : Data G (members 7935) (members 1155072) (members 0) (members 65536) (fun i : V=>if i.val=16 then members 7528704 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7935).erase 5=members 7903 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 dat (by decide +kernel) (eq.symm ▸ g43)
theorem g45 : Good G 4 (members 3351) := by
  have dat : Data G (members 3351) (members 2621440) (members 6) (members 2621440) (fun i : V=>if i.val=19 then members 2179716 else if i.val=21 then members 823366 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g46 : Good G 4 (members 3359) := by
  have dat : Data G (members 3359) (members 270336) (members 19) (members 270336) (fun i : V=>if i.val=13 then members 921635 else if i.val=18 then members 1122449 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 3359).erase 3=members 3351 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g45)
theorem g47 : Good G 4 (members 7455) := by
  have dat : Data G (members 7455) (members 12599296) (members 1024) (members 4210688) (fun i : V=>if i.val=14 then members 12625472 else if i.val=22 then members 8480384 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7455).erase 12=members 3359 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 dat (by decide +kernel) (eq.symm ▸ g46)
theorem g48 : Good G 4 (members 7583) := by
  have dat : Data G (members 7583) (members 4489216) (members 4) (members 32768) (fun i : V=>if i.val=15 then members 6570532 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7583).erase 7=members 7455 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 dat (by decide +kernel) (eq.symm ▸ g47)
theorem g49 : Good G 4 (members 7647) := by
  have dat : Data G (members 7647) (members 2310144) (members 0) (members 196608) (fun i : V=>if i.val=16 then members 15613984 else if i.val=17 then members 15065600 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7647).erase 6=members 7583 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 dat (by decide +kernel) (eq.symm ▸ g48)
theorem g50 : Good G 4 (members 7679) := by
  have dat : Data G (members 7679) (members 1155072) (members 0) (members 1048576) (fun i : V=>if i.val=20 then members 15065600 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7679).erase 5=members 7647 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 dat (by decide +kernel) (eq.symm ▸ g49)
theorem g51 : Good G 4 (members 799) := by
  have dat : Data G (members 799) (members 8912896) (members 10) (members 8912896) (fun i : V=>if i.val=19 then members 8539170 else if i.val=23 then members 570434 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g52 : Good G 4 (members 927) := by
  have dat : Data G (members 927) (members 163840) (members 266) (members 163840) (fun i : V=>if i.val=15 then members 2244898 else if i.val=17 then members 570434 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 927).erase 7=members 799 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 dat (by decide +kernel) (eq.symm ▸ g51)
theorem g53 : Good G 4 (members 5023) := by
  have dat : Data G (members 5023) (members 12599296) (members 512) (members 4210688) (fun i : V=>if i.val=14 then members 12625472 else if i.val=22 then members 8506880 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 5023).erase 12=members 927 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 dat (by decide +kernel) (eq.symm ▸ g52)
theorem g54 : Good G 4 (members 7071) := by
  have dat : Data G (members 7071) (members 4726784) (members 1) (members 8192) (fun i : V=>if i.val=13 then members 4867105 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7071).erase 11=members 5023 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 dat (by decide +kernel) (eq.symm ▸ g53)
theorem g55 : Good G 4 (members 7135) := by
  have dat : Data G (members 7135) (members 2310144) (members 0) (members 2162688) (fun i : V=>if i.val=16 then members 15613984 else if i.val=21 then members 13362176 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7135).erase 6=members 7071 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 dat (by decide +kernel) (eq.symm ▸ g54)
theorem g56 : Good G 4 (members 7167) := by
  have dat : Data G (members 7167) (members 1155072) (members 0) (members 1048576) (fun i : V=>if i.val=20 then members 13362176 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 7167).erase 5=members 7135 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 dat (by decide +kernel) (eq.symm ▸ g55)
theorem g57 : Good G 4 (members 1559) := by
  have dat : Data G (members 1559) (members 163840) (members 1026) (members 163840) (fun i : V=>if i.val=15 then members 2244898 else if i.val=17 then members 570434 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g58 : Good G 4 (members 1567) := by
  have dat : Data G (members 1567) (members 286720) (members 515) (members 286720) (fun i : V=>if i.val=13 then members 411683 else if i.val=14 then members 307778 else if i.val=18 then members 1073539 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 1567).erase 3=members 1559 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g57)
theorem g59 : Good G 4 (members 1823) := by
  have dat : Data G (members 1823) (members 786432) (members 7) (members 786432) (fun i : V=>if i.val=18 then members 1581251 else if i.val=19 then members 411683 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 1823).erase 8=members 1567 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 dat (by decide +kernel) (eq.symm ▸ g58)
theorem g60 : Good G 4 (members 1855) := by
  have dat : Data G (members 1855) (members 106496) (members 1536) (members 106496) (fun i : V=>if i.val=13 then members 497664 else if i.val=15 then members 2699392 else if i.val=16 then members 12625472 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 1855).erase 5=members 1823 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 dat (by decide +kernel) (eq.symm ▸ g59)
theorem g61 : Good G 4 (members 5951) := by
  have dat : Data G (members 5951) (members 9453568) (members 2) (members 16384) (fun i : V=>if i.val=14 then members 9734210 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 5951).erase 12=members 1855 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 dat (by decide +kernel) (eq.symm ▸ g60)
theorem g62 : Good G 4 (members 6079) := by
  have dat : Data G (members 6079) (members 4620288) (members 0) (members 4325376) (fun i : V=>if i.val=17 then members 14458944 else if i.val=22 then members 9947136 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 6079).erase 7=members 5951 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 dat (by decide +kernel) (eq.symm ▸ g61)
theorem g63 : Good G 4 (members 6143) := by
  have dat : Data G (members 6143) (members 2310144) (members 0) (members 2097152) (fun i : V=>if i.val=21 then members 9947136 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 6143).erase 6=members 6079 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 dat (by decide +kernel) (eq.symm ▸ g62)
theorem g64 : Good G 4 (members 1887) := by
  have dat : Data G (members 1887) (members 212992) (members 1025) (members 212992) (fun i : V=>if i.val=14 then members 497664 else if i.val=16 then members 4867105 else if i.val=17 then members 615553 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 1887).erase 6=members 1823 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 dat (by decide +kernel) (eq.symm ▸ g59)
theorem g65 : Good G 4 (members 3935) := by
  have dat : Data G (members 3935) (members 2629632) (members 2) (members 8192) (fun i : V=>if i.val=13 then members 3018786 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 3935).erase 11=members 1887 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 dat (by decide +kernel) (eq.symm ▸ g64)
theorem g66 : Good G 4 (members 4063) := by
  have dat : Data G (members 4063) (members 4620288) (members 0) (members 4227072) (fun i : V=>if i.val=15 then members 15613984 else if i.val=22 then members 3125248 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4063).erase 7=members 3935 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 dat (by decide +kernel) (eq.symm ▸ g65)
theorem g67 : Good G 4 (members 4095) := by
  have dat : Data G (members 4095) (members 1155072) (members 0) (members 1048576) (fun i : V=>if i.val=20 then members 3125248 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4095).erase 5=members 4063 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 dat (by decide +kernel) (eq.symm ▸ g66)
theorem s68 : Safe (members 8191) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 8191=Ex8191d0.z := by decide +kernel
    have fee := Ex8191d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 8191).erase 0=members 8190 := by decide +kernel
      change Safe ((members 8191).erase (0 : V))
      rw [e]; exact (plain g5)
    · intro _; have e : (members 8191).erase 1=members 8189 := by decide +kernel
      change Safe ((members 8191).erase (1 : V))
      rw [e]; exact (plain g11)
    · intro _; have e : (members 8191).erase 2=members 8187 := by decide +kernel
      change Safe ((members 8191).erase (2 : V))
      rw [e]; exact (plain g17)
    · intro _; have e : (members 8191).erase 3=members 8183 := by decide +kernel
      change Safe ((members 8191).erase (3 : V))
      rw [e]; exact (plain g23)
    · intro _; have e : (members 8191).erase 4=members 8175 := by decide +kernel
      change Safe ((members 8191).erase (4 : V))
      rw [e]; exact (plain g29)
    · intro _; have e : (members 8191).erase 5=members 8159 := by decide +kernel
      change Safe ((members 8191).erase (5 : V))
      rw [e]; exact (plain g35)
    · intro _; have e : (members 8191).erase 6=members 8127 := by decide +kernel
      change Safe ((members 8191).erase (6 : V))
      rw [e]; exact (plain g36)
    · intro _; have e : (members 8191).erase 7=members 8063 := by decide +kernel
      change Safe ((members 8191).erase (7 : V))
      rw [e]; exact (plain g42)
    · intro _; have e : (members 8191).erase 8=members 7935 := by decide +kernel
      change Safe ((members 8191).erase (8 : V))
      rw [e]; exact (plain g44)
    · intro _; have e : (members 8191).erase 9=members 7679 := by decide +kernel
      change Safe ((members 8191).erase (9 : V))
      rw [e]; exact (plain g50)
    · intro _; have e : (members 8191).erase 10=members 7167 := by decide +kernel
      change Safe ((members 8191).erase (10 : V))
      rw [e]; exact (plain g56)
    · intro _; have e : (members 8191).erase 11=members 6143 := by decide +kernel
      change Safe ((members 8191).erase (11 : V))
      rw [e]; exact (plain g63)
    · intro _; have e : (members 8191).erase 12=members 4095 := by decide +kernel
      change Safe ((members 8191).erase (12 : V))
      rw [e]; exact (plain g67)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g69 : Good G 4 (members 13187) := by
  have dat : Data G (members 13187) (members 12582912) (members 8704) (members 12582912) (fun i : V=>if i.val=22 then members 8490504 else if i.val=23 then members 4294156 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g70 : Good G 4 (members 14211) := by
  have dat : Data G (members 14211) (members 1310720) (members 8195) (members 1310720) (fun i : V=>if i.val=18 then members 1148940 else if i.val=20 then members 411683 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 14211).erase 10=members 13187 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 dat (by decide +kernel) (eq.symm ▸ g69)
theorem g71 : Good G 4 (members 14275) := by
  have dat : Data G (members 14275) (members 2293760) (members 12288) (members 2293760) (fun i : V=>if i.val=16 then members 14811192 else if i.val=17 then members 2723852 else if i.val=21 then members 497664 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 14275).erase 6=members 14211 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 dat (by decide +kernel) (eq.symm ▸ g70)
theorem g72 : Good G 4 (members 14291) := by
  have dat : Data G (members 14291) (members 573440) (members 9218) (members 573440) (fun i : V=>if i.val=14 then members 3702798 else if i.val=15 then members 2900006 else if i.val=19 then members 1361926 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 14291).erase 4=members 14275 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 dat (by decide +kernel) (eq.symm ▸ g71)
theorem g73 : Good G 4 (members 26115) := by
  have dat : Data G (members 26115) (members 1048584) (members 3) (members 1048584) (fun i : V=>if i.val=3 then members 1312855 else if i.val=20 then members 2232634 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g74 : Good G 4 (members 26371) := by
  have dat : Data G (members 26371) (members 589832) (members 1025) (members 589832) (fun i : V=>if i.val=3 then members 856069 else if i.val=16 then members 4719725 else if i.val=19 then members 203801 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 26371).erase 8=members 26115 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 dat (by decide +kernel) (eq.symm ▸ g73)
theorem g75 : Good G 4 (members 26499) := by
  have dat : Data G (members 26499) (members 425984) (members 24578) (members 425984) (fun i : V=>if i.val=15 then members 2494514 else if i.val=17 then members 823366 else if i.val=18 then members 2789386 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 26499).erase 7=members 26371 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 dat (by decide +kernel) (eq.symm ▸ g74)
theorem g76 : Good G 4 (members 46850) := by
  have dat : Data G (members 46850) (members 1048608) (members 258) (members 1048608) (fun i : V=>if i.val=5 then members 1051103 else if i.val=20 then members 411683 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g77 : Good G 4 (members 46914) := by
  have dat : Data G (members 46914) (members 212992) (members 41984) (members 212992) (fun i : V=>if i.val=14 then members 1247257 else if i.val=16 then members 4867105 else if i.val=17 then members 607365 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 46914).erase 6=members 46850 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 dat (by decide +kernel) (eq.symm ▸ g76)
theorem g78 : Good G 4 (members 42754) := by
  have dat : Data G (members 42754) (members 65568) (members 1536) (members 65568) (fun i : V=>if i.val=5 then members 73373 else if i.val=16 then members 4457077 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g79 : Good G 4 (members 59138) := by
  have dat : Data G (members 59138) (members 1048600) (members 258) (members 1048600) (fun i : V=>if i.val=3 then members 1312855 else if i.val=4 then members 1573071 else if i.val=20 then members 2232634 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 59138).erase 14=members 42754 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 dat (by decide +kernel) (eq.symm ▸ g78)
theorem g80 : Good G 4 (members 72725) := by
  have dat : Data G (members 72725) (members 10485760) (members 65552) (members 10485760) (fun i : V=>if i.val=21 then members 8659538 else if i.val=23 then members 2122626 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g81 : Good G 4 (members 73237) := by
  have dat : Data G (members 73237) (members 1572864) (members 65541) (members 1572864) (fun i : V=>if i.val=19 then members 1073539 else if i.val=20 then members 802855 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 73237).erase 9=members 72725 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 dat (by decide +kernel) (eq.symm ▸ g80)
theorem g82 : Good G 4 (members 73365) := by
  have dat : Data G (members 73365) (members 4358144) (members 66560) (members 4358144) (fun i : V=>if i.val=15 then members 6439200 else if i.val=17 then members 5284160 else if i.val=22 then members 189698 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 73365).erase 7=members 73237 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 dat (by decide +kernel) (eq.symm ▸ g81)
theorem g83 : Good G 4 (members 73373) := by
  have dat : Data G (members 73373) (members 286720) (members 66049) (members 286720) (fun i : V=>if i.val=13 then members 933923 else if i.val=14 then members 1843267 else if i.val=18 then members 1204483 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 73373).erase 3=members 73365 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g82)
theorem g84 : Good G 4 (members 79489) := by
  have dat : Data G (members 79489) (members 1048608) (members 129) (members 1048608) (fun i : V=>if i.val=5 then members 1051103 else if i.val=20 then members 411683 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g85 : Good G 4 (members 79505) := by
  have dat : Data G (members 79505) (members 573440) (members 74752) (members 573440) (fun i : V=>if i.val=14 then members 1605710 else if i.val=15 then members 2900006 else if i.val=19 then members 183554 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 79505).erase 4=members 79489 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 dat (by decide +kernel) (eq.symm ▸ g84)
theorem g86 : Good G 4 (members 83585) := by
  have dat : Data G (members 83585) (members 32832) (members 1536) (members 32832) (fun i : V=>if i.val=6 then members 171274 else if i.val=15 then members 8653426 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g87 : Good G 4 (members 91777) := by
  have dat : Data G (members 91777) (members 131112) (members 1025) (members 131112) (fun i : V=>if i.val=3 then members 399411 else if i.val=5 then members 171274 else if i.val=17 then members 4719725 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 91777).erase 13=members 83585 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 dat (by decide +kernel) (eq.symm ▸ g86)
theorem g88 : Good G 4 (members 112128) := by
  have dat : Data G (members 112128) (members 1048576) (members 106496) (members 1048576) (fun i : V=>if i.val=20 then members 411683 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g89 : Good G 4 (members 165122) := by
  have dat : Data G (members 165122) (members 128) (members 1282) (members 128) (fun i : V=>if i.val=7 then members 268919 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g90 : Good G 4 (members 173314) := by
  have dat : Data G (members 173314) (members 36) (members 1282) (members 36) (fun i : V=>if i.val=2 then members 8392442 else if i.val=5 then members 73373 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 173314).erase 13=members 165122 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 dat (by decide +kernel) (eq.symm ▸ g89)
theorem g91 : Good G 4 (members 177410) := by
  have dat : Data G (members 177410) (members 5242884) (members 33024) (members 5242884) (fun i : V=>if i.val=2 then members 13631576 else if i.val=20 then members 4457077 else if i.val=22 then members 1116317 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 177410).erase 12=members 173314 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 dat (by decide +kernel) (eq.symm ▸ g90)
theorem g92 : Good G 4 (members 181506) := by
  have dat : Data G (members 181506) (members 80) (members 1282) (members 80) (fun i : V=>if i.val=4 then members 529647 else if i.val=6 then members 73373 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 181506).erase 14=members 165122 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 dat (by decide +kernel) (eq.symm ▸ g89)
theorem g93 : Good G 4 (members 189698) := by
  have dat : Data G (members 189698) (members 44) (members 1282) (members 44) (fun i : V=>if i.val=2 then members 8392442 else if i.val=3 then members 268919 else if i.val=5 then members 73373 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 189698).erase 13=members 181506 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 dat (by decide +kernel) (eq.symm ▸ g92)
theorem g94 : Good G 4 (members 168968) := by
  have dat : Data G (members 168968) (members 128) (members 5128) (members 128) (fun i : V=>if i.val=7 then members 268919 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g95 : Good G 4 (members 234504) := by
  have dat : Data G (members 234504) (members 96) (members 5128) (members 96) (fun i : V=>if i.val=5 then members 14291 else if i.val=6 then members 20391 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 234504).erase 16=members 168968 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 dat (by decide +kernel) (eq.symm ▸ g94)
theorem g96 : Good G 4 (members 236552) := by
  have dat : Data G (members 236552) (members 6291488) (members 131080) (members 6291488) (fun i : V=>if i.val=5 then members 6300432 else if i.val=21 then members 4457077 else if i.val=22 then members 2114470 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 236552).erase 11=members 234504 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 dat (by decide +kernel) (eq.symm ▸ g95)
theorem g97 : Good G 4 (members 287234) := by
  have dat : Data G (members 287234) (members 8) (members 514) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g98 : Good G 4 (members 287233) := by
  have dat : Data G (members 287233) (members 8) (members 513) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g99 : Good G 4 (members 286723) := by
  have dat : Data G (members 286723) (members 8) (members 3) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g100 : Good G 4 (members 279043) := by
  have dat : Data G (members 279043) (members 8) (members 515) (members 8) (fun i : V=>if i.val=3 then members 14291 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g101 : Good G 4 (members 270851) := by
  have dat : Data G (members 270851) (members 8) (members 515) (members 8) (fun i : V=>if i.val=3 then members 20391 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g102 : Good G 4 (members 25091) := by
  have dat : Data G (members 25091) (members 8) (members 515) (members 8) (fun i : V=>if i.val=3 then members 268919 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem s103 : Safe (members 287235) := by
  apply branch
  · intro D live sem zero small eq
    exact Or.inl eq
  · intro v
    fin_cases v
    · intro _; have e : (members 287235).erase 0=members 287234 := by decide +kernel
      change Safe ((members 287235).erase (0 : V))
      rw [e]; exact (plain g97)
    · intro _; have e : (members 287235).erase 1=members 287233 := by decide +kernel
      change Safe ((members 287235).erase (1 : V))
      rw [e]; exact (plain g98)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 287235).erase 9=members 286723 := by decide +kernel
      change Safe ((members 287235).erase (9 : V))
      rw [e]; exact (plain g99)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 287235).erase 13=members 279043 := by decide +kernel
      change Safe ((members 287235).erase (13 : V))
      rw [e]; exact (plain g100)
    · intro _; have e : (members 287235).erase 14=members 270851 := by decide +kernel
      change Safe ((members 287235).erase (14 : V))
      rw [e]; exact (plain g101)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 287235).erase 18=members 25091 := by decide +kernel
      change Safe ((members 287235).erase (18 : V))
      rw [e]; exact (plain g102)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g104 : Good G 4 (members 330244) := by
  have dat : Data G (members 330244) (members 256) (members 2564) (members 256) (fun i : V=>if i.val=8 then members 529647 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g105 : Good G 4 (members 363012) := by
  have dat : Data G (members 363012) (members 160) (members 2564) (members 160) (fun i : V=>if i.val=5 then members 14291 else if i.val=7 then members 138555 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 363012).erase 15=members 330244 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 dat (by decide +kernel) (eq.symm ▸ g104)
theorem g106 : Good G 4 (members 379396) := by
  have dat : Data G (members 379396) (members 88) (members 2564) (members 88) (fun i : V=>if i.val=3 then members 14291 else if i.val=4 then members 529647 else if i.val=6 then members 138555 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 379396).erase 14=members 363012 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 dat (by decide +kernel) (eq.symm ▸ g105)
theorem g107 : Good G 4 (members 432130) := by
  have dat : Data G (members 432130) (members 4194304) (members 425984) (members 4194304) (fun i : V=>if i.val=22 then members 91777 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g108 : Good G 4 (members 497664) := by
  have dat : Data G (members 497664) (members 128) (members 71680) (members 128) (fun i : V=>if i.val=7 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g109 : Good G 4 (members 533507) := by
  have dat : Data G (members 533507) (members 2048) (members 1027) (members 2048) (fun i : V=>if i.val=11 then members 2102206 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g110 : Good G 4 (members 664579) := by
  have dat : Data G (members 664579) (members 516) (members 1027) (members 516) (fun i : V=>if i.val=2 then members 8392442 else if i.val=9 then members 1051103 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 664579).erase 17=members 533507 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 dat (by decide +kernel) (eq.symm ▸ g109)
theorem g111 : Good G 4 (members 680963) := by
  have dat : Data G (members 680963) (members 2097176) (members 131074) (members 2097176) (fun i : V=>if i.val=3 then members 2363958 else if i.val=4 then members 2134798 else if i.val=21 then members 9439450 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 680963).erase 14=members 664579 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 dat (by decide +kernel) (eq.symm ▸ g110)
theorem g112 : Good G 4 (members 726016) := by
  have dat : Data G (members 726016) (members 64) (members 529408) (members 64) (fun i : V=>if i.val=6 then members 20391 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g113 : Good G 4 (members 758784) := by
  have dat : Data G (members 758784) (members 48) (members 136192) (members 48) (fun i : V=>if i.val=4 then members 20391 else if i.val=5 then members 14291 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 758784).erase 15=members 726016 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 dat (by decide +kernel) (eq.symm ▸ g112)
theorem g114 : Good G 4 (members 766976) := by
  have dat : Data G (members 766976) (members 36) (members 529408) (members 36) (fun i : V=>if i.val=2 then members 8392442 else if i.val=5 then members 1051103 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 766976).erase 13=members 758784 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 dat (by decide +kernel) (eq.symm ▸ g113)
theorem g115 : Good G 4 (members 790594) := by
  have dat : Data G (members 790594) (members 256) (members 4162) (members 256) (fun i : V=>if i.val=8 then members 73373 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g116 : Good G 4 (members 823362) := by
  have dat : Data G (members 823362) (members 144) (members 4162) (members 144) (fun i : V=>if i.val=4 then members 20391 else if i.val=7 then members 138555 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 823362).erase 15=members 790594 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 dat (by decide +kernel) (eq.symm ▸ g115)
theorem g117 : Good G 4 (members 831554) := by
  have dat : Data G (members 831554) (members 2088) (members 4162) (members 2088) (fun i : V=>if i.val=3 then members 20391 else if i.val=5 then members 73373 else if i.val=11 then members 2102206 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 831554).erase 13=members 823362 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 dat (by decide +kernel) (eq.symm ▸ g116)
theorem g118 : Good G 4 (members 1441795) := by
  have dat : Data G (members 1441795) (members 128) (members 1048579) (members 128) (fun i : V=>if i.val=7 then members 40782 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g119 : Good G 4 (members 1458179) := by
  have dat : Data G (members 1458179) (members 72) (members 1048579) (members 72) (fun i : V=>if i.val=3 then members 14291 else if i.val=6 then members 73373 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 1458179).erase 14=members 1441795 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 dat (by decide +kernel) (eq.symm ▸ g118)
theorem g120 : Good G 4 (members 1982467) := by
  have dat : Data G (members 1982467) (members 784) (members 3) (members 272) (fun i : V=>if i.val=4 then members 40782 else if i.val=8 then members 73373 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 1982467).erase 19=members 1458179 := by decide +kernel
  exact .pivot _ _ _ _ _ 19 dat (by decide +kernel) (eq.symm ▸ g119)
theorem g121 : Good G 4 (members 1990659) := by
  have dat : Data G (members 1990659) (members 2092) (members 3) (members 2084) (fun i : V=>if i.val=2 then members 8392442 else if i.val=5 then members 40782 else if i.val=11 then members 2102206 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 1990659).erase 13=members 1982467 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 dat (by decide +kernel) (eq.symm ▸ g120)
theorem g122 : Good G 4 (members 2887682) := by
  have dat : Data G (members 2887682) (members 256) (members 2101250) (members 256) (fun i : V=>if i.val=8 then members 73373 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g123 : Good G 4 (members 3018754) := by
  have dat : Data G (members 3018754) (members 192) (members 528386) (members 192) (fun i : V=>if i.val=6 then members 20391 else if i.val=7 then members 40782 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 3018754).erase 17=members 2887682 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 dat (by decide +kernel) (eq.symm ▸ g122)
theorem g124 : Good G 4 (members 3026946) := by
  have dat : Data G (members 3026946) (members 2052) (members 266242) (members 2052) (fun i : V=>if i.val=2 then members 8392442 else if i.val=11 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 3026946).erase 13=members 3018754 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 dat (by decide +kernel) (eq.symm ▸ g123)
theorem g125 : Good G 4 (members 3059714) := by
  have dat : Data G (members 3059714) (members 145) (members 12290) (members 145) (fun i : V=>if i.val=0 then members 8392442 else if i.val=4 then members 20391 else if i.val=7 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 3059714).erase 15=members 3026946 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 dat (by decide +kernel) (eq.symm ▸ g124)
theorem g126 : Good G 4 (members 3026944) := by
  have dat : Data G (members 3026944) (members 2048) (members 397312) (members 2048) (fun i : V=>if i.val=11 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g127 : Good G 4 (members 3059712) := by
  have dat : Data G (members 3059712) (members 129) (members 536576) (members 129) (fun i : V=>if i.val=0 then members 8392442 else if i.val=7 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 3059712).erase 15=members 3026944 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 dat (by decide +kernel) (eq.symm ▸ g126)
theorem g128 : Good G 4 (members 3125248) := by
  have dat : Data G (members 3125248) (members 96) (members 790528) (members 96) (fun i : V=>if i.val=5 then members 1051103 else if i.val=6 then members 20391 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 3125248).erase 16=members 3059712 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 dat (by decide +kernel) (eq.symm ▸ g127)
theorem g129 : Good G 4 (members 4261392) := by
  have dat : Data G (members 4261392) (members 524288) (members 4260864) (members 524288) (fun i : V=>if i.val=19 then members 150819 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g130 : Good G 4 (members 4261400) := by
  have dat : Data G (members 4261400) (members 278528) (members 4260352) (members 278528) (fun i : V=>if i.val=14 then members 301638 else if i.val=18 then members 1067399 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4261400).erase 3=members 4261392 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g129)
theorem g131 : Good G 4 (members 4261380) := by
  have dat : Data G (members 4261380) (members 131072) (members 4260864) (members 131072) (fun i : V=>if i.val=17 then members 537795 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g132 : Good G 4 (members 4260880) := by
  have dat : Data G (members 4260880) (members 0) (members 4260880) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g133 : Good G 4 (members 4260868) := by
  have dat : Data G (members 4260868) (members 0) (members 4260868) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g134 : Good G 4 (members 4259860) := by
  have dat : Data G (members 4259860) (members 0) (members 4259860) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g135 : Good G 4 (members 4195348) := by
  have dat : Data G (members 4195348) (members 0) (members 4195348) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g136 : Good G 4 (members 66580) := by
  have dat : Data G (members 66580) (members 0) (members 66580) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem s137 : Safe (members 4260884) := by
  apply branch
  · intro D live sem zero small eq
    exact Or.inr (Or.inr eq)
  · intro v
    fin_cases v
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260884).erase 2=members 4260880 := by decide +kernel
      change Safe ((members 4260884).erase (2 : V))
      rw [e]; exact (plain g132)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260884).erase 4=members 4260868 := by decide +kernel
      change Safe ((members 4260884).erase (4 : V))
      rw [e]; exact (plain g133)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260884).erase 10=members 4259860 := by decide +kernel
      change Safe ((members 4260884).erase (10 : V))
      rw [e]; exact (plain g134)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260884).erase 16=members 4195348 := by decide +kernel
      change Safe ((members 4260884).erase (16 : V))
      rw [e]; exact (plain g135)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260884).erase 22=members 66580 := by decide +kernel
      change Safe ((members 4260884).erase (22 : V))
      rw [e]; exact (plain g136)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g138 : Good G 4 (members 4260372) := by
  have dat : Data G (members 4260372) (members 131072) (members 4259856) (members 131072) (fun i : V=>if i.val=17 then members 537795 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g139 : Good G 4 (members 4195860) := by
  have dat : Data G (members 4195860) (members 131072) (members 4195344) (members 131072) (fun i : V=>if i.val=17 then members 537795 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g140 : Good G 4 (members 67092) := by
  have dat : Data G (members 67092) (members 131072) (members 66576) (members 131072) (fun i : V=>if i.val=17 then members 537795 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem s141 : Safe (members 4261396) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4261396=Ex4261396d0.z := by decide +kernel
    have fee := Ex4261396d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261396).erase 2=members 4261392 := by decide +kernel
      change Safe ((members 4261396).erase (2 : V))
      rw [e]; exact (plain g129)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261396).erase 4=members 4261380 := by decide +kernel
      change Safe ((members 4261396).erase (4 : V))
      rw [e]; exact (plain g131)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261396).erase 9=members 4260884 := by decide +kernel
      change Safe ((members 4261396).erase (9 : V))
      rw [e]; exact s137
    · intro _; have e : (members 4261396).erase 10=members 4260372 := by decide +kernel
      change Safe ((members 4261396).erase (10 : V))
      rw [e]; exact (plain g138)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261396).erase 16=members 4195860 := by decide +kernel
      change Safe ((members 4261396).erase (16 : V))
      rw [e]; exact (plain g139)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261396).erase 22=members 67092 := by decide +kernel
      change Safe ((members 4261396).erase (22 : V))
      rw [e]; exact (plain g140)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g142 : Good G 4 (members 4261384) := by
  have dat : Data G (members 4261384) (members 262144) (members 4260352) (members 262144) (fun i : V=>if i.val=18 then members 1057235 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g143 : Good G 4 (members 4261388) := by
  have dat : Data G (members 4261388) (members 139264) (members 4260864) (members 139264) (fun i : V=>if i.val=13 then members 150819 else if i.val=17 then members 537795 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4261388).erase 2=members 4261384 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 dat (by decide +kernel) (eq.symm ▸ g142)
theorem g144 : Good G 4 (members 4260888) := by
  have dat : Data G (members 4260888) (members 16384) (members 4260864) (members 16384) (fun i : V=>if i.val=14 then members 46914 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g145 : Good G 4 (members 4260876) := by
  have dat : Data G (members 4260876) (members 8192) (members 4260864) (members 8192) (fun i : V=>if i.val=13 then members 150819 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g146 : Good G 4 (members 4259868) := by
  have dat : Data G (members 4259868) (members 8192) (members 4259856) (members 8192) (fun i : V=>if i.val=13 then members 150819 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g147 : Good G 4 (members 4195356) := by
  have dat : Data G (members 4195356) (members 8192) (members 4195344) (members 8192) (fun i : V=>if i.val=13 then members 150819 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g148 : Good G 4 (members 66588) := by
  have dat : Data G (members 66588) (members 8192) (members 66576) (members 8192) (fun i : V=>if i.val=13 then members 150819 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem s149 : Safe (members 4260892) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4260892=Ex4260892d0.z := by decide +kernel
    have fee := Ex4260892d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260892).erase 2=members 4260888 := by decide +kernel
      change Safe ((members 4260892).erase (2 : V))
      rw [e]; exact (plain g144)
    · intro _; have e : (members 4260892).erase 3=members 4260884 := by decide +kernel
      change Safe ((members 4260892).erase (3 : V))
      rw [e]; exact s137
    · intro _; have e : (members 4260892).erase 4=members 4260876 := by decide +kernel
      change Safe ((members 4260892).erase (4 : V))
      rw [e]; exact (plain g145)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260892).erase 10=members 4259868 := by decide +kernel
      change Safe ((members 4260892).erase (10 : V))
      rw [e]; exact (plain g146)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260892).erase 16=members 4195356 := by decide +kernel
      change Safe ((members 4260892).erase (16 : V))
      rw [e]; exact (plain g147)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260892).erase 22=members 66588 := by decide +kernel
      change Safe ((members 4260892).erase (22 : V))
      rw [e]; exact (plain g148)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g150 : Good G 4 (members 4260380) := by
  have dat : Data G (members 4260380) (members 24576) (members 4260352) (members 24576) (fun i : V=>if i.val=13 then members 150819 else if i.val=14 then members 46914 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4260380).erase 3=members 4260372 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g138)
theorem g151 : Good G 4 (members 4195868) := by
  have dat : Data G (members 4195868) (members 24576) (members 4195840) (members 24576) (fun i : V=>if i.val=13 then members 150819 else if i.val=14 then members 46914 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4195868).erase 3=members 4195860 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g139)
theorem g152 : Good G 4 (members 67100) := by
  have dat : Data G (members 67100) (members 24576) (members 67072) (members 24576) (fun i : V=>if i.val=13 then members 150819 else if i.val=14 then members 46914 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 67100).erase 3=members 67092 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g140)
theorem s153 : Safe (members 4261404) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4261404=Ex4261404d0.z := by decide +kernel
    have fee := Ex4261404d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261404).erase 2=members 4261400 := by decide +kernel
      change Safe ((members 4261404).erase (2 : V))
      rw [e]; exact (plain g130)
    · intro _; have e : (members 4261404).erase 3=members 4261396 := by decide +kernel
      change Safe ((members 4261404).erase (3 : V))
      rw [e]; exact s141
    · intro _; have e : (members 4261404).erase 4=members 4261388 := by decide +kernel
      change Safe ((members 4261404).erase (4 : V))
      rw [e]; exact (plain g143)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261404).erase 9=members 4260892 := by decide +kernel
      change Safe ((members 4261404).erase (9 : V))
      rw [e]; exact s149
    · intro _; have e : (members 4261404).erase 10=members 4260380 := by decide +kernel
      change Safe ((members 4261404).erase (10 : V))
      rw [e]; exact (plain g150)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261404).erase 16=members 4195868 := by decide +kernel
      change Safe ((members 4261404).erase (16 : V))
      rw [e]; exact (plain g151)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261404).erase 22=members 67100 := by decide +kernel
      change Safe ((members 4261404).erase (22 : V))
      rw [e]; exact (plain g152)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g154 : Good G 4 (members 4261377) := by
  have dat : Data G (members 4261377) (members 1048576) (members 4259841) (members 1048576) (fun i : V=>if i.val=20 then members 399411 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g155 : Good G 4 (members 4261393) := by
  have dat : Data G (members 4261393) (members 557056) (members 4260864) (members 557056) (fun i : V=>if i.val=15 then members 2625710 else if i.val=19 then members 171274 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4261393).erase 4=members 4261377 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 dat (by decide +kernel) (eq.symm ▸ g154)
theorem g156 : Good G 4 (members 4260873) := by
  have dat : Data G (members 4260873) (members 262144) (members 4259841) (members 262144) (fun i : V=>if i.val=18 then members 1057235 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g157 : Good G 4 (members 4260360) := by
  have dat : Data G (members 4260360) (members 0) (members 4260360) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g158 : Good G 4 (members 4260353) := by
  have dat : Data G (members 4260353) (members 0) (members 4260353) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g159 : Good G 4 (members 4259849) := by
  have dat : Data G (members 4259849) (members 0) (members 4259849) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g160 : Good G 4 (members 4194825) := by
  have dat : Data G (members 4194825) (members 0) (members 4194825) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g161 : Good G 4 (members 66057) := by
  have dat : Data G (members 66057) (members 0) (members 66057) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem s162 : Safe (members 4260361) := by
  apply branch
  · intro D live sem zero small eq
    exact Or.inr (Or.inl eq)
  · intro v
    fin_cases v
    · intro _; have e : (members 4260361).erase 0=members 4260360 := by decide +kernel
      change Safe ((members 4260361).erase (0 : V))
      rw [e]; exact (plain g157)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260361).erase 3=members 4260353 := by decide +kernel
      change Safe ((members 4260361).erase (3 : V))
      rw [e]; exact (plain g158)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260361).erase 9=members 4259849 := by decide +kernel
      change Safe ((members 4260361).erase (9 : V))
      rw [e]; exact (plain g159)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260361).erase 16=members 4194825 := by decide +kernel
      change Safe ((members 4260361).erase (16 : V))
      rw [e]; exact (plain g160)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260361).erase 22=members 66057 := by decide +kernel
      change Safe ((members 4260361).erase (22 : V))
      rw [e]; exact (plain g161)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g163 : Good G 4 (members 4195849) := by
  have dat : Data G (members 4195849) (members 262144) (members 4194817) (members 262144) (fun i : V=>if i.val=18 then members 1057235 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g164 : Good G 4 (members 67081) := by
  have dat : Data G (members 67081) (members 262144) (members 66049) (members 262144) (fun i : V=>if i.val=18 then members 1057235 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem s165 : Safe (members 4261385) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4261385=Ex4261385d0.z := by decide +kernel
    have fee := Ex4261385d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4261385).erase 0=members 4261384 := by decide +kernel
      change Safe ((members 4261385).erase (0 : V))
      rw [e]; exact (plain g142)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261385).erase 3=members 4261377 := by decide +kernel
      change Safe ((members 4261385).erase (3 : V))
      rw [e]; exact (plain g154)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261385).erase 9=members 4260873 := by decide +kernel
      change Safe ((members 4261385).erase (9 : V))
      rw [e]; exact (plain g156)
    · intro _; have e : (members 4261385).erase 10=members 4260361 := by decide +kernel
      change Safe ((members 4261385).erase (10 : V))
      rw [e]; exact s162
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261385).erase 16=members 4195849 := by decide +kernel
      change Safe ((members 4261385).erase (16 : V))
      rw [e]; exact (plain g163)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261385).erase 22=members 67081 := by decide +kernel
      change Safe ((members 4261385).erase (22 : V))
      rw [e]; exact (plain g164)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g166 : Good G 4 (members 4260889) := by
  have dat : Data G (members 4260889) (members 49152) (members 4260864) (members 49152) (fun i : V=>if i.val=14 then members 46914 else if i.val=15 then members 2114470 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4260889).erase 4=members 4260873 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 dat (by decide +kernel) (eq.symm ▸ g156)
theorem g167 : Good G 4 (members 4260376) := by
  have dat : Data G (members 4260376) (members 16384) (members 4260352) (members 16384) (fun i : V=>if i.val=14 then members 46914 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g168 : Good G 4 (members 4260369) := by
  have dat : Data G (members 4260369) (members 32768) (members 4260352) (members 32768) (fun i : V=>if i.val=15 then members 2114470 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g169 : Good G 4 (members 4259865) := by
  have dat : Data G (members 4259865) (members 16384) (members 4259841) (members 16384) (fun i : V=>if i.val=14 then members 46914 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g170 : Good G 4 (members 4194841) := by
  have dat : Data G (members 4194841) (members 16384) (members 4194817) (members 16384) (fun i : V=>if i.val=14 then members 46914 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g171 : Good G 4 (members 66073) := by
  have dat : Data G (members 66073) (members 16384) (members 66049) (members 16384) (fun i : V=>if i.val=14 then members 46914 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem s172 : Safe (members 4260377) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4260377=Ex4260377d0.z := by decide +kernel
    have fee := Ex4260377d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4260377).erase 0=members 4260376 := by decide +kernel
      change Safe ((members 4260377).erase (0 : V))
      rw [e]; exact (plain g167)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260377).erase 3=members 4260369 := by decide +kernel
      change Safe ((members 4260377).erase (3 : V))
      rw [e]; exact (plain g168)
    · intro _; have e : (members 4260377).erase 4=members 4260361 := by decide +kernel
      change Safe ((members 4260377).erase (4 : V))
      rw [e]; exact s162
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260377).erase 9=members 4259865 := by decide +kernel
      change Safe ((members 4260377).erase (9 : V))
      rw [e]; exact (plain g169)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260377).erase 16=members 4194841 := by decide +kernel
      change Safe ((members 4260377).erase (16 : V))
      rw [e]; exact (plain g170)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260377).erase 22=members 66073 := by decide +kernel
      change Safe ((members 4260377).erase (22 : V))
      rw [e]; exact (plain g171)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g173 : Good G 4 (members 4195865) := by
  have dat : Data G (members 4195865) (members 49152) (members 4195840) (members 49152) (fun i : V=>if i.val=14 then members 46914 else if i.val=15 then members 2114470 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4195865).erase 4=members 4195849 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 dat (by decide +kernel) (eq.symm ▸ g163)
theorem g174 : Good G 4 (members 67097) := by
  have dat : Data G (members 67097) (members 49152) (members 67072) (members 49152) (fun i : V=>if i.val=14 then members 46914 else if i.val=15 then members 2114470 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 67097).erase 4=members 67081 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 dat (by decide +kernel) (eq.symm ▸ g164)
theorem s175 : Safe (members 4261401) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4261401=Ex4261401d0.z := by decide +kernel
    have fee := Ex4261401d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4261401).erase 0=members 4261400 := by decide +kernel
      change Safe ((members 4261401).erase (0 : V))
      rw [e]; exact (plain g130)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261401).erase 3=members 4261393 := by decide +kernel
      change Safe ((members 4261401).erase (3 : V))
      rw [e]; exact (plain g155)
    · intro _; have e : (members 4261401).erase 4=members 4261385 := by decide +kernel
      change Safe ((members 4261401).erase (4 : V))
      rw [e]; exact s165
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261401).erase 9=members 4260889 := by decide +kernel
      change Safe ((members 4261401).erase (9 : V))
      rw [e]; exact (plain g166)
    · intro _; have e : (members 4261401).erase 10=members 4260377 := by decide +kernel
      change Safe ((members 4261401).erase (10 : V))
      rw [e]; exact s172
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261401).erase 16=members 4195865 := by decide +kernel
      change Safe ((members 4261401).erase (16 : V))
      rw [e]; exact (plain g173)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261401).erase 22=members 67097 := by decide +kernel
      change Safe ((members 4261401).erase (22 : V))
      rw [e]; exact (plain g174)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g176 : Good G 4 (members 4260869) := by
  have dat : Data G (members 4260869) (members 2097152) (members 4259844) (members 2097152) (fun i : V=>if i.val=21 then members 301638 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g177 : Good G 4 (members 4261381) := by
  have dat : Data G (members 4261381) (members 1179648) (members 4259841) (members 1179648) (fun i : V=>if i.val=17 then members 1057235 else if i.val=20 then members 399411 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4261381).erase 9=members 4260869 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 dat (by decide +kernel) (eq.symm ▸ g176)
theorem g178 : Good G 4 (members 4260881) := by
  have dat : Data G (members 4260881) (members 32768) (members 4260864) (members 32768) (fun i : V=>if i.val=15 then members 2114470 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g179 : Good G 4 (members 4259861) := by
  have dat : Data G (members 4259861) (members 32768) (members 4259844) (members 32768) (fun i : V=>if i.val=15 then members 2114470 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g180 : Good G 4 (members 4195349) := by
  have dat : Data G (members 4195349) (members 32768) (members 4195332) (members 32768) (fun i : V=>if i.val=15 then members 2114470 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g181 : Good G 4 (members 66581) := by
  have dat : Data G (members 66581) (members 32768) (members 66564) (members 32768) (fun i : V=>if i.val=15 then members 2114470 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem s182 : Safe (members 4260885) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4260885=Ex4260885d0.z := by decide +kernel
    have fee := Ex4260885d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4260885).erase 0=members 4260884 := by decide +kernel
      change Safe ((members 4260885).erase (0 : V))
      rw [e]; exact s137
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260885).erase 2=members 4260881 := by decide +kernel
      change Safe ((members 4260885).erase (2 : V))
      rw [e]; exact (plain g178)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260885).erase 4=members 4260869 := by decide +kernel
      change Safe ((members 4260885).erase (4 : V))
      rw [e]; exact (plain g176)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260885).erase 10=members 4259861 := by decide +kernel
      change Safe ((members 4260885).erase (10 : V))
      rw [e]; exact (plain g179)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260885).erase 16=members 4195349 := by decide +kernel
      change Safe ((members 4260885).erase (16 : V))
      rw [e]; exact (plain g180)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260885).erase 22=members 66581 := by decide +kernel
      change Safe ((members 4260885).erase (22 : V))
      rw [e]; exact (plain g181)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g183 : Good G 4 (members 4260373) := by
  have dat : Data G (members 4260373) (members 163840) (members 4259840) (members 163840) (fun i : V=>if i.val=15 then members 2244898 else if i.val=17 then members 570434 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g184 : Good G 4 (members 4195861) := by
  have dat : Data G (members 4195861) (members 163840) (members 4195328) (members 163840) (fun i : V=>if i.val=15 then members 2244898 else if i.val=17 then members 570434 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g185 : Good G 4 (members 67093) := by
  have dat : Data G (members 67093) (members 163840) (members 66560) (members 163840) (fun i : V=>if i.val=15 then members 2244898 else if i.val=17 then members 570434 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem s186 : Safe (members 4261397) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4261397=Ex4261397d0.z := by decide +kernel
    have fee := Ex4261397d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4261397).erase 0=members 4261396 := by decide +kernel
      change Safe ((members 4261397).erase (0 : V))
      rw [e]; exact s141
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261397).erase 2=members 4261393 := by decide +kernel
      change Safe ((members 4261397).erase (2 : V))
      rw [e]; exact (plain g155)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261397).erase 4=members 4261381 := by decide +kernel
      change Safe ((members 4261397).erase (4 : V))
      rw [e]; exact (plain g177)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261397).erase 9=members 4260885 := by decide +kernel
      change Safe ((members 4261397).erase (9 : V))
      rw [e]; exact s182
    · intro _; have e : (members 4261397).erase 10=members 4260373 := by decide +kernel
      change Safe ((members 4261397).erase (10 : V))
      rw [e]; exact (plain g183)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261397).erase 16=members 4195861 := by decide +kernel
      change Safe ((members 4261397).erase (16 : V))
      rw [e]; exact (plain g184)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261397).erase 22=members 67093 := by decide +kernel
      change Safe ((members 4261397).erase (22 : V))
      rw [e]; exact (plain g185)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g187 : Good G 4 (members 4260877) := by
  have dat : Data G (members 4260877) (members 270336) (members 4259841) (members 270336) (fun i : V=>if i.val=13 then members 399411 else if i.val=18 then members 1057235 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4260877).erase 3=members 4260869 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g176)
theorem g188 : Good G 4 (members 4260364) := by
  have dat : Data G (members 4260364) (members 8192) (members 4260352) (members 8192) (fun i : V=>if i.val=13 then members 150819 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g189 : Good G 4 (members 4260357) := by
  have dat : Data G (members 4260357) (members 131072) (members 4259841) (members 131072) (fun i : V=>if i.val=17 then members 537795 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g190 : Good G 4 (members 4259853) := by
  have dat : Data G (members 4259853) (members 8192) (members 4259841) (members 8192) (fun i : V=>if i.val=13 then members 150819 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g191 : Good G 4 (members 4194829) := by
  have dat : Data G (members 4194829) (members 8192) (members 4194817) (members 8192) (fun i : V=>if i.val=13 then members 150819 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g192 : Good G 4 (members 66061) := by
  have dat : Data G (members 66061) (members 8192) (members 66049) (members 8192) (fun i : V=>if i.val=13 then members 150819 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem s193 : Safe (members 4260365) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4260365=Ex4260365d0.z := by decide +kernel
    have fee := Ex4260365d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4260365).erase 0=members 4260364 := by decide +kernel
      change Safe ((members 4260365).erase (0 : V))
      rw [e]; exact (plain g188)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260365).erase 2=members 4260361 := by decide +kernel
      change Safe ((members 4260365).erase (2 : V))
      rw [e]; exact s162
    · intro _; have e : (members 4260365).erase 3=members 4260357 := by decide +kernel
      change Safe ((members 4260365).erase (3 : V))
      rw [e]; exact (plain g189)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260365).erase 9=members 4259853 := by decide +kernel
      change Safe ((members 4260365).erase (9 : V))
      rw [e]; exact (plain g190)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260365).erase 16=members 4194829 := by decide +kernel
      change Safe ((members 4260365).erase (16 : V))
      rw [e]; exact (plain g191)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260365).erase 22=members 66061 := by decide +kernel
      change Safe ((members 4260365).erase (22 : V))
      rw [e]; exact (plain g192)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g194 : Good G 4 (members 4195853) := by
  have dat : Data G (members 4195853) (members 139264) (members 4195329) (members 139264) (fun i : V=>if i.val=13 then members 150819 else if i.val=17 then members 537795 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4195853).erase 2=members 4195849 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 dat (by decide +kernel) (eq.symm ▸ g163)
theorem g195 : Good G 4 (members 67085) := by
  have dat : Data G (members 67085) (members 139264) (members 66561) (members 139264) (fun i : V=>if i.val=13 then members 150819 else if i.val=17 then members 537795 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 67085).erase 2=members 67081 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 dat (by decide +kernel) (eq.symm ▸ g164)
theorem s196 : Safe (members 4261389) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4261389=Ex4261389d0.z := by decide +kernel
    have fee := Ex4261389d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4261389).erase 0=members 4261388 := by decide +kernel
      change Safe ((members 4261389).erase (0 : V))
      rw [e]; exact (plain g143)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261389).erase 2=members 4261385 := by decide +kernel
      change Safe ((members 4261389).erase (2 : V))
      rw [e]; exact s165
    · intro _; have e : (members 4261389).erase 3=members 4261381 := by decide +kernel
      change Safe ((members 4261389).erase (3 : V))
      rw [e]; exact (plain g177)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261389).erase 9=members 4260877 := by decide +kernel
      change Safe ((members 4261389).erase (9 : V))
      rw [e]; exact (plain g187)
    · intro _; have e : (members 4261389).erase 10=members 4260365 := by decide +kernel
      change Safe ((members 4261389).erase (10 : V))
      rw [e]; exact s193
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261389).erase 16=members 4195853 := by decide +kernel
      change Safe ((members 4261389).erase (16 : V))
      rw [e]; exact (plain g194)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261389).erase 22=members 67085 := by decide +kernel
      change Safe ((members 4261389).erase (22 : V))
      rw [e]; exact (plain g195)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g197 : Good G 4 (members 4259869) := by
  have dat : Data G (members 4259869) (members 24576) (members 4259841) (members 24576) (fun i : V=>if i.val=13 then members 150819 else if i.val=14 then members 46914 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4259869).erase 3=members 4259861 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g179)
theorem g198 : Good G 4 (members 4195357) := by
  have dat : Data G (members 4195357) (members 24576) (members 4195329) (members 24576) (fun i : V=>if i.val=13 then members 150819 else if i.val=14 then members 46914 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4195357).erase 3=members 4195349 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g180)
theorem g199 : Good G 4 (members 66589) := by
  have dat : Data G (members 66589) (members 24576) (members 66561) (members 24576) (fun i : V=>if i.val=13 then members 150819 else if i.val=14 then members 46914 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 66589).erase 3=members 66581 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g181)
theorem s200 : Safe (members 4260893) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4260893=Ex4260893d0.z := by decide +kernel
    have fee := Ex4260893d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4260893).erase 0=members 4260892 := by decide +kernel
      change Safe ((members 4260893).erase (0 : V))
      rw [e]; exact s149
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260893).erase 2=members 4260889 := by decide +kernel
      change Safe ((members 4260893).erase (2 : V))
      rw [e]; exact (plain g166)
    · intro _; have e : (members 4260893).erase 3=members 4260885 := by decide +kernel
      change Safe ((members 4260893).erase (3 : V))
      rw [e]; exact s182
    · intro _; have e : (members 4260893).erase 4=members 4260877 := by decide +kernel
      change Safe ((members 4260893).erase (4 : V))
      rw [e]; exact (plain g187)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260893).erase 10=members 4259869 := by decide +kernel
      change Safe ((members 4260893).erase (10 : V))
      rw [e]; exact (plain g197)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260893).erase 16=members 4195357 := by decide +kernel
      change Safe ((members 4260893).erase (16 : V))
      rw [e]; exact (plain g198)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260893).erase 22=members 66589 := by decide +kernel
      change Safe ((members 4260893).erase (22 : V))
      rw [e]; exact (plain g199)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g201 : Good G 4 (members 4194837) := by
  have dat : Data G (members 4194837) (members 32768) (members 4194820) (members 32768) (fun i : V=>if i.val=15 then members 2114470 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g202 : Good G 4 (members 4194845) := by
  have dat : Data G (members 4194845) (members 24576) (members 4194817) (members 24576) (fun i : V=>if i.val=13 then members 150819 else if i.val=14 then members 46914 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4194845).erase 3=members 4194837 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g201)
theorem g203 : Good G 4 (members 66069) := by
  have dat : Data G (members 66069) (members 32768) (members 66052) (members 32768) (fun i : V=>if i.val=15 then members 2114470 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g204 : Good G 4 (members 66077) := by
  have dat : Data G (members 66077) (members 24576) (members 66049) (members 24576) (fun i : V=>if i.val=13 then members 150819 else if i.val=14 then members 46914 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 66077).erase 3=members 66069 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g203)
theorem s205 : Safe (members 4260381) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4260381=Ex4260381d0.z := by decide +kernel
    have fee := Ex4260381d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4260381).erase 0=members 4260380 := by decide +kernel
      change Safe ((members 4260381).erase (0 : V))
      rw [e]; exact (plain g150)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260381).erase 2=members 4260377 := by decide +kernel
      change Safe ((members 4260381).erase (2 : V))
      rw [e]; exact s172
    · intro _; have e : (members 4260381).erase 3=members 4260373 := by decide +kernel
      change Safe ((members 4260381).erase (3 : V))
      rw [e]; exact (plain g183)
    · intro _; have e : (members 4260381).erase 4=members 4260365 := by decide +kernel
      change Safe ((members 4260381).erase (4 : V))
      rw [e]; exact s193
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260381).erase 9=members 4259869 := by decide +kernel
      change Safe ((members 4260381).erase (9 : V))
      rw [e]; exact (plain g197)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260381).erase 16=members 4194845 := by decide +kernel
      change Safe ((members 4260381).erase (16 : V))
      rw [e]; exact (plain g202)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260381).erase 22=members 66077 := by decide +kernel
      change Safe ((members 4260381).erase (22 : V))
      rw [e]; exact (plain g204)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g206 : Good G 4 (members 4195869) := by
  have dat : Data G (members 4195869) (members 286720) (members 4194817) (members 286720) (fun i : V=>if i.val=13 then members 411683 else if i.val=14 then members 307778 else if i.val=18 then members 1073539 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4195869).erase 3=members 4195861 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g184)
theorem g207 : Good G 4 (members 67101) := by
  have dat : Data G (members 67101) (members 286720) (members 66049) (members 286720) (fun i : V=>if i.val=13 then members 411683 else if i.val=14 then members 307778 else if i.val=18 then members 1073539 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 67101).erase 3=members 67093 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 dat (by decide +kernel) (eq.symm ▸ g185)
theorem s208 : Safe (members 4261405) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4261405=Ex4261405d0.z := by decide +kernel
    have fee := Ex4261405d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4261405).erase 0=members 4261404 := by decide +kernel
      change Safe ((members 4261405).erase (0 : V))
      rw [e]; exact s153
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261405).erase 2=members 4261401 := by decide +kernel
      change Safe ((members 4261405).erase (2 : V))
      rw [e]; exact s175
    · intro _; have e : (members 4261405).erase 3=members 4261397 := by decide +kernel
      change Safe ((members 4261405).erase (3 : V))
      rw [e]; exact s186
    · intro _; have e : (members 4261405).erase 4=members 4261389 := by decide +kernel
      change Safe ((members 4261405).erase (4 : V))
      rw [e]; exact s196
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261405).erase 9=members 4260893 := by decide +kernel
      change Safe ((members 4261405).erase (9 : V))
      rw [e]; exact s200
    · intro _; have e : (members 4261405).erase 10=members 4260381 := by decide +kernel
      change Safe ((members 4261405).erase (10 : V))
      rw [e]; exact s205
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261405).erase 16=members 4195869 := by decide +kernel
      change Safe ((members 4261405).erase (16 : V))
      rw [e]; exact (plain g206)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261405).erase 22=members 67101 := by decide +kernel
      change Safe ((members 4261405).erase (22 : V))
      rw [e]; exact (plain g207)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g209 : Good G 4 (members 4269585) := by
  have dat : Data G (members 4269585) (members 2621472) (members 4194304) (members 2621472) (fun i : V=>if i.val=5 then members 2658318 else if i.val=19 then members 2244898 else if i.val=21 then members 9175138 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g210 : Good G 4 (members 4276737) := by
  have dat : Data G (members 4276737) (members 64) (members 4194817) (members 64) (fun i : V=>if i.val=6 then members 138555 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g211 : Good G 4 (members 4284929) := by
  have dat : Data G (members 4284929) (members 40) (members 4194817) (members 40) (fun i : V=>if i.val=3 then members 268919 else if i.val=5 then members 40782 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4284929).erase 13=members 4276737 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 dat (by decide +kernel) (eq.symm ▸ g210)
theorem g212 : Good G 4 (members 4285953) := by
  have dat : Data G (members 4285953) (members 3145736) (members 4259840) (members 3145736) (fun i : V=>if i.val=3 then members 3407894 else if i.val=20 then members 2232634 else if i.val=21 then members 1083726 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4285953).erase 10=members 4284929 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 dat (by decide +kernel) (eq.symm ▸ g211)
theorem g213 : Good G 4 (members 4522497) := by
  have dat : Data G (members 4522497) (members 128) (members 66049) (members 128) (fun i : V=>if i.val=7 then members 40782 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g214 : Good G 4 (members 4538881) := by
  have dat : Data G (members 4538881) (members 72) (members 4194817) (members 72) (fun i : V=>if i.val=3 then members 14291 else if i.val=6 then members 138555 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4538881).erase 14=members 4522497 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 dat (by decide +kernel) (eq.symm ▸ g213)
theorem g215 : Good G 4 (members 4547073) := by
  have dat : Data G (members 4547073) (members 2088) (members 513) (members 2080) (fun i : V=>if i.val=5 then members 40782 else if i.val=11 then members 529647 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4547073).erase 13=members 4538881 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 dat (by decide +kernel) (eq.symm ▸ g214)
theorem g216 : Good G 4 (members 4785153) := by
  have dat : Data G (members 4785153) (members 256) (members 4195329) (members 256) (fun i : V=>if i.val=8 then members 268919 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g217 : Good G 4 (members 4801537) := by
  have dat : Data G (members 4801537) (members 80) (members 4195329) (members 80) (fun i : V=>if i.val=4 then members 40782 else if i.val=6 then members 138555 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4801537).erase 14=members 4785153 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 dat (by decide +kernel) (eq.symm ▸ g216)
theorem g218 : Good G 4 (members 4809729) := by
  have dat : Data G (members 4809729) (members 2056) (members 66561) (members 2056) (fun i : V=>if i.val=3 then members 268919 else if i.val=11 then members 2102206 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4809729).erase 13=members 4801537 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 dat (by decide +kernel) (eq.symm ▸ g217)
theorem g219 : Good G 4 (members 4940801) := by
  have dat : Data G (members 4940801) (members 196) (members 525313) (members 196) (fun i : V=>if i.val=2 then members 8392442 else if i.val=6 then members 2102206 else if i.val=7 then members 40782 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4940801).erase 17=members 4809729 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 dat (by decide +kernel) (eq.symm ▸ g218)
theorem g220 : Good G 4 (members 5849089) := by
  have dat : Data G (members 5849089) (members 4096) (members 589825) (members 4096) (fun i : V=>if i.val=12 then members 8392442 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g221 : Good G 4 (members 6111233) := by
  have dat : Data G (members 6111233) (members 264) (members 5242881) (members 264) (fun i : V=>if i.val=3 then members 14291 else if i.val=8 then members 8392442 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 6111233).erase 18=members 5849089 := by decide +kernel
  exact .pivot _ _ _ _ _ 18 dat (by decide +kernel) (eq.symm ▸ g220)
theorem g222 : Good G 4 (members 6242305) := by
  have dat : Data G (members 6242305) (members 192) (members 1572865) (members 192) (fun i : V=>if i.val=6 then members 2102206 else if i.val=7 then members 40782 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 6242305).erase 17=members 6111233 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 dat (by decide +kernel) (eq.symm ▸ g221)
theorem g223 : Good G 4 (members 6250497) := by
  have dat : Data G (members 6250497) (members 2088) (members 131073) (members 2080) (fun i : V=>if i.val=5 then members 40782 else if i.val=11 then members 2102206 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 6250497).erase 13=members 6242305 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 dat (by decide +kernel) (eq.symm ▸ g222)
theorem g224 : Good G 4 (members 3686402) := by
  have dat : Data G (members 3686402) (members 16) (members 3145730) (members 16) (fun i : V=>if i.val=4 then members 40782 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g225 : Good G 4 (members 3948546) := by
  have dat : Data G (members 3948546) (members 1032) (members 524290) (members 8) (fun i : V=>if i.val=3 then members 14291 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 3948546).erase 18=members 3686402 := by decide +kernel
  exact .pivot _ _ _ _ _ 18 dat (by decide +kernel) (eq.symm ▸ g224)
theorem g226 : Good G 4 (members 3981314) := by
  have dat : Data G (members 3981314) (members 49) (members 262146) (members 33) (fun i : V=>if i.val=0 then members 8392442 else if i.val=5 then members 14291 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 3981314).erase 15=members 3948546 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 dat (by decide +kernel) (eq.symm ▸ g225)
theorem g227 : Good G 4 (members 4112386) := by
  have dat : Data G (members 4112386) (members 192) (members 1572866) (members 192) (fun i : V=>if i.val=6 then members 73373 else if i.val=7 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4112386).erase 17=members 3981314 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 dat (by decide +kernel) (eq.symm ▸ g226)
theorem g228 : Good G 4 (members 4120578) := by
  have dat : Data G (members 4120578) (members 2088) (members 131074) (members 2080) (fun i : V=>if i.val=5 then members 73373 else if i.val=11 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4120578).erase 13=members 4112386 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 dat (by decide +kernel) (eq.symm ▸ g227)
theorem g229 : Good G 4 (members 12509186) := by
  have dat : Data G (members 12509186) (members 4357) (members 2) (members 4352) (fun i : V=>if i.val=8 then members 73373 else if i.val=12 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 12509186).erase 23=members 4120578 := by decide +kernel
  exact .pivot _ _ _ _ _ 23 dat (by decide +kernel) (eq.symm ▸ g228)
theorem g230 : Good G 4 (members 3981312) := by
  have dat : Data G (members 3981312) (members 1040) (members 0) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g231 : Good G 4 (members 12369920) := by
  have dat : Data G (members 12369920) (members 257) (members 1064960) (members 256) (fun i : V=>if i.val=8 then members 73373 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 12369920).erase 23=members 3981312 := by decide +kernel
  exact .pivot _ _ _ _ _ 23 dat (by decide +kernel) (eq.symm ▸ g230)
theorem g232 : Good G 4 (members 12500992) := by
  have dat : Data G (members 12500992) (members 192) (members 9961472) (members 192) (fun i : V=>if i.val=6 then members 73373 else if i.val=7 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 12500992).erase 17=members 12369920 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 dat (by decide +kernel) (eq.symm ▸ g231)
theorem g233 : Good G 4 (members 16695296) := by
  have dat : Data G (members 16695296) (members 6272) (members 0) (members 2048) (fun i : V=>if i.val=11 then members 14291 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 16695296).erase 22=members 12500992 := by decide +kernel
  exact .pivot _ _ _ _ _ 22 dat (by decide +kernel) (eq.symm ▸ g232)
theorem g234 : Good G 4 (members 16760832) := by
  have dat : Data G (members 16760832) (members 352) (members 4194304) (members 32) (fun i : V=>if i.val=5 then members 14291 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 16760832).erase 16=members 16695296 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 dat (by decide +kernel) (eq.symm ▸ g233)
theorem g235 : Good G 4 (members 4071424) := by
  have dat : Data G (members 4071424) (members 2048) (members 1441792) (members 2048) (fun i : V=>if i.val=11 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g236 : Good G 4 (members 12460032) := by
  have dat : Data G (members 12460032) (members 260) (members 3145728) (members 256) (fun i : V=>if i.val=8 then members 73373 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 12460032).erase 23=members 4071424 := by decide +kernel
  exact .pivot _ _ _ _ _ 23 dat (by decide +kernel) (eq.symm ▸ g235)
theorem g237 : Good G 4 (members 12492800) := by
  have dat : Data G (members 12492800) (members 160) (members 11010048) (members 160) (fun i : V=>if i.val=5 then members 73373 else if i.val=7 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 12492800).erase 15=members 12460032 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 dat (by decide +kernel) (eq.symm ▸ g236)
theorem g238 : Good G 4 (members 16687104) := by
  have dat : Data G (members 16687104) (members 6272) (members 0) (members 4096) (fun i : V=>if i.val=12 then members 20391 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 16687104).erase 22=members 12492800 := by decide +kernel
  exact .pivot _ _ _ _ _ 22 dat (by decide +kernel) (eq.symm ▸ g237)
theorem g239 : Good G 4 (members 16752640) := by
  have dat : Data G (members 16752640) (members 352) (members 4194304) (members 64) (fun i : V=>if i.val=6 then members 20391 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 16752640).erase 16=members 16687104 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 dat (by decide +kernel) (eq.symm ▸ g238)
theorem g240 : Good G 4 (members 1990656) := by
  have dat : Data G (members 1990656) (members 520) (members 0) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g241 : Good G 4 (members 10379264) := by
  have dat : Data G (members 10379264) (members 260) (members 1064960) (members 256) (fun i : V=>if i.val=8 then members 73373 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 10379264).erase 23=members 1990656 := by decide +kernel
  exact .pivot _ _ _ _ _ 23 dat (by decide +kernel) (eq.symm ▸ g240)
theorem g242 : Good G 4 (members 12476416) := by
  have dat : Data G (members 12476416) (members 2112) (members 9699328) (members 2112) (fun i : V=>if i.val=6 then members 73373 else if i.val=11 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 12476416).erase 21=members 10379264 := by decide +kernel
  exact .pivot _ _ _ _ _ 21 dat (by decide +kernel) (eq.symm ▸ g241)
theorem g243 : Good G 4 (members 16670720) := by
  have dat : Data G (members 16670720) (members 6272) (members 0) (members 128) (fun i : V=>if i.val=7 then members 40782 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 16670720).erase 22=members 12476416 := by decide +kernel
  exact .pivot _ _ _ _ _ 22 dat (by decide +kernel) (eq.symm ▸ g242)
theorem g244 : Good G 4 (members 16736256) := by
  have dat : Data G (members 16736256) (members 352) (members 4194304) (members 32) (fun i : V=>if i.val=5 then members 40782 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 16736256).erase 16=members 16670720 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 dat (by decide +kernel) (eq.symm ▸ g243)
theorem g245 : Good G 4 (members 12509184) := by
  have dat : Data G (members 12509184) (members 161) (members 540672) (members 160) (fun i : V=>if i.val=5 then members 73373 else if i.val=7 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 12509184).erase 15=members 12476416 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 dat (by decide +kernel) (eq.symm ▸ g242)
theorem g246 : Good G 4 (members 16703488) := by
  have dat : Data G (members 16703488) (members 6272) (members 0) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  have eq : (members 16703488).erase 22=members 12509184 := by decide +kernel
  exact .pivot _ _ _ _ _ 22 dat (by decide +kernel) (eq.symm ▸ g245)
theorem g247 : Good G 4 (members 12378112) := by
  have dat : Data G (members 12378112) (members 2080) (members 8667136) (members 2080) (fun i : V=>if i.val=5 then members 73373 else if i.val=11 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 12378112).erase 13=members 12369920 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 dat (by decide +kernel) (eq.symm ▸ g231)
theorem g248 : Good G 4 (members 16572416) := by
  have dat : Data G (members 16572416) (members 6272) (members 0) (members 128) (fun i : V=>if i.val=7 then members 138555 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 16572416).erase 22=members 12378112 := by decide +kernel
  exact .pivot _ _ _ _ _ 22 dat (by decide +kernel) (eq.symm ▸ g247)
theorem g249 : Good G 4 (members 16637952) := by
  have dat : Data G (members 16637952) (members 352) (members 4194304) (members 64) (fun i : V=>if i.val=6 then members 138555 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 16637952).erase 16=members 16572416 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 dat (by decide +kernel) (eq.symm ▸ g248)
theorem g250 : Good G 4 (members 10141696) := by
  have dat : Data G (members 10141696) (members 4096) (members 688128) (members 4096) (fun i : V=>if i.val=12 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g251 : Good G 4 (members 12238848) := by
  have dat : Data G (members 12238848) (members 65) (members 1572864) (members 64) (fun i : V=>if i.val=6 then members 73373 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 12238848).erase 21=members 10141696 := by decide +kernel
  exact .pivot _ _ _ _ _ 21 dat (by decide +kernel) (eq.symm ▸ g250)
theorem g252 : Good G 4 (members 12247040) := by
  have dat : Data G (members 12247040) (members 2080) (members 8536064) (members 2080) (fun i : V=>if i.val=5 then members 73373 else if i.val=11 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 12247040).erase 13=members 12238848 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 dat (by decide +kernel) (eq.symm ▸ g251)
theorem g253 : Good G 4 (members 16441344) := by
  have dat : Data G (members 16441344) (members 6272) (members 0) (members 128) (fun i : V=>if i.val=7 then members 268919 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 16441344).erase 22=members 12247040 := by decide +kernel
  exact .pivot _ _ _ _ _ 22 dat (by decide +kernel) (eq.symm ▸ g252)
theorem g254 : Good G 4 (members 16506880) := by
  have dat : Data G (members 16506880) (members 352) (members 4194304) (members 256) (fun i : V=>if i.val=8 then members 268919 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 16506880).erase 16=members 16441344 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 dat (by decide +kernel) (eq.symm ▸ g253)
theorem g255 : Good G 4 (members 11821056) := by
  have dat : Data G (members 11821056) (members 4096) (members 2367488) (members 4096) (fun i : V=>if i.val=12 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g256 : Good G 4 (members 11952128) := by
  have dat : Data G (members 11952128) (members 68) (members 1310720) (members 64) (fun i : V=>if i.val=6 then members 73373 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 11952128).erase 17=members 11821056 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 dat (by decide +kernel) (eq.symm ▸ g255)
theorem g257 : Good G 4 (members 11984896) := by
  have dat : Data G (members 11984896) (members 160) (members 10502144) (members 160) (fun i : V=>if i.val=5 then members 73373 else if i.val=7 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 11984896).erase 15=members 11952128 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 dat (by decide +kernel) (eq.symm ▸ g256)
theorem g258 : Good G 4 (members 16179200) := by
  have dat : Data G (members 16179200) (members 6272) (members 0) (members 2048) (fun i : V=>if i.val=11 then members 529647 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 16179200).erase 22=members 11984896 := by decide +kernel
  exact .pivot _ _ _ _ _ 22 dat (by decide +kernel) (eq.symm ▸ g257)
theorem g259 : Good G 4 (members 16244736) := by
  have dat : Data G (members 16244736) (members 352) (members 4194304) (members 256) (fun i : V=>if i.val=8 then members 529647 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 16244736).erase 16=members 16179200 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 dat (by decide +kernel) (eq.symm ▸ g258)
theorem g260 : Good G 4 (members 2940928) := by
  have dat : Data G (members 2940928) (members 2048) (members 311296) (members 2048) (fun i : V=>if i.val=11 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ dat (by decide +kernel)
theorem g261 : Good G 4 (members 11329536) := by
  have dat : Data G (members 11329536) (members 257) (members 24576) (members 256) (fun i : V=>if i.val=8 then members 73373 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 11329536).erase 23=members 2940928 := by decide +kernel
  exact .pivot _ _ _ _ _ 23 dat (by decide +kernel) (eq.symm ▸ g260)
theorem g262 : Good G 4 (members 11460608) := by
  have dat : Data G (members 11460608) (members 192) (members 8921088) (members 192) (fun i : V=>if i.val=6 then members 73373 else if i.val=7 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 11460608).erase 17=members 11329536 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 dat (by decide +kernel) (eq.symm ▸ g261)
theorem g263 : Good G 4 (members 15654912) := by
  have dat : Data G (members 15654912) (members 6272) (members 0) (members 4096) (fun i : V=>if i.val=12 then members 1051103 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 15654912).erase 22=members 11460608 := by decide +kernel
  exact .pivot _ _ _ _ _ 22 dat (by decide +kernel) (eq.symm ▸ g262)
theorem g264 : Good G 4 (members 15720448) := by
  have dat : Data G (members 15720448) (members 352) (members 4194304) (members 32) (fun i : V=>if i.val=5 then members 1051103 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 15720448).erase 16=members 15654912 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 dat (by decide +kernel) (eq.symm ▸ g263)
theorem g265 : Good G 4 (members 10412032) := by
  have dat : Data G (members 10412032) (members 160) (members 8929280) (members 160) (fun i : V=>if i.val=5 then members 73373 else if i.val=7 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 10412032).erase 15=members 10379264 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 dat (by decide +kernel) (eq.symm ▸ g241)
theorem g266 : Good G 4 (members 14606336) := by
  have dat : Data G (members 14606336) (members 6272) (members 0) (members 2048) (fun i : V=>if i.val=11 then members 2102206 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 14606336).erase 22=members 10412032 := by decide +kernel
  exact .pivot _ _ _ _ _ 22 dat (by decide +kernel) (eq.symm ▸ g265)
theorem g267 : Good G 4 (members 14671872) := by
  have dat : Data G (members 14671872) (members 352) (members 4194304) (members 64) (fun i : V=>if i.val=6 then members 2102206 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 14671872).erase 16=members 14606336 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 dat (by decide +kernel) (eq.symm ▸ g266)
theorem g268 : Good G 4 (members 12574720) := by
  have dat : Data G (members 12574720) (members 352) (members 0) (members 0) (fun i : V=>∅) := dataBit_ok (by decide +kernel)
  have eq : (members 12574720).erase 16=members 12509184 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 dat (by decide +kernel) (eq.symm ▸ g245)
theorem g269 : Good G 4 (members 4087808) := by
  have dat : Data G (members 4087808) (members 72) (members 1572864) (members 64) (fun i : V=>if i.val=6 then members 73373 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4087808).erase 14=members 4071424 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 dat (by decide +kernel) (eq.symm ▸ g235)
theorem g270 : Good G 4 (members 4120576) := by
  have dat : Data G (members 4120576) (members 160) (members 2637824) (members 160) (fun i : V=>if i.val=5 then members 73373 else if i.val=7 then members 4196221 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 4120576).erase 15=members 4087808 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 dat (by decide +kernel) (eq.symm ▸ g269)
theorem g271 : Good G 4 (members 8314880) := by
  have dat : Data G (members 8314880) (members 6272) (members 0) (members 4096) (fun i : V=>if i.val=12 then members 8392442 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8314880).erase 22=members 4120576 := by decide +kernel
  exact .pivot _ _ _ _ _ 22 dat (by decide +kernel) (eq.symm ▸ g270)
theorem g272 : Good G 4 (members 8380416) := by
  have dat : Data G (members 8380416) (members 352) (members 4194304) (members 256) (fun i : V=>if i.val=8 then members 8392442 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (members 8380416).erase 16=members 8314880 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 dat (by decide +kernel) (eq.symm ▸ g271)
theorem s273 : Safe (members 16769024) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 16769024=Ex16769024d0.z := by decide +kernel
    have fee := Ex16769024d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 16769024).erase 13=members 16760832 := by decide +kernel
      change Safe ((members 16769024).erase (13 : V))
      rw [e]; exact (plain g234)
    · intro _; have e : (members 16769024).erase 14=members 16752640 := by decide +kernel
      change Safe ((members 16769024).erase (14 : V))
      rw [e]; exact (plain g239)
    · intro _; have e : (members 16769024).erase 15=members 16736256 := by decide +kernel
      change Safe ((members 16769024).erase (15 : V))
      rw [e]; exact (plain g244)
    · intro _; have e : (members 16769024).erase 16=members 16703488 := by decide +kernel
      change Safe ((members 16769024).erase (16 : V))
      rw [e]; exact (plain g246)
    · intro _; have e : (members 16769024).erase 17=members 16637952 := by decide +kernel
      change Safe ((members 16769024).erase (17 : V))
      rw [e]; exact (plain g249)
    · intro _; have e : (members 16769024).erase 18=members 16506880 := by decide +kernel
      change Safe ((members 16769024).erase (18 : V))
      rw [e]; exact (plain g254)
    · intro _; have e : (members 16769024).erase 19=members 16244736 := by decide +kernel
      change Safe ((members 16769024).erase (19 : V))
      rw [e]; exact (plain g259)
    · intro _; have e : (members 16769024).erase 20=members 15720448 := by decide +kernel
      change Safe ((members 16769024).erase (20 : V))
      rw [e]; exact (plain g264)
    · intro _; have e : (members 16769024).erase 21=members 14671872 := by decide +kernel
      change Safe ((members 16769024).erase (21 : V))
      rw [e]; exact (plain g267)
    · intro _; have e : (members 16769024).erase 22=members 12574720 := by decide +kernel
      change Safe ((members 16769024).erase (22 : V))
      rw [e]; exact (plain g268)
    · intro _; have e : (members 16769024).erase 23=members 8380416 := by decide +kernel
      change Safe ((members 16769024).erase (23 : V))
      rw [e]; exact (plain g272)
theorem allRoots (r : R) : Safe (zone r) := by
  fin_cases r
  · exact s68
  · exact (plain g72)
  · exact (plain g75)
  · exact (plain g77)
  · exact (plain g79)
  · exact (plain g83)
  · exact (plain g85)
  · exact (plain g87)
  · exact (plain g88)
  · exact (plain g91)
  · exact (plain g93)
  · exact (plain g96)
  · exact s103
  · exact (plain g106)
  · exact (plain g107)
  · exact (plain g108)
  · exact (plain g111)
  · exact (plain g114)
  · exact (plain g117)
  · exact (plain g121)
  · exact (plain g125)
  · exact (plain g128)
  · exact s208
  · exact (plain g209)
  · exact (plain g212)
  · exact (plain g215)
  · exact (plain g219)
  · exact (plain g223)
  · exact (plain g229)
  · exact s273

theorem reduce {D : Dag} (h : StrictLive 24 D) (hc : sem_Comp 24 G D) (small : D.length≤42) :
    ∃ Q : Dag, StrictLive 24 Q ∧ sem_Comp 24 G Q ∧ Q.length = D.length ∧
      Bzero 24 Q=0 ∧ Exceptional (ineligSet 24 Q) := by
  classical
  have ind : ∀ i∈ineligSet 24 D,∀ j∈ineligSet 24 D,¬G i j := by
    intro i hi j hj ed
    rcases sem_elig_cover Budget9792.regular h hc ed with a|b
    · exact sem_mem_inelig.mp hi a
    · exact sem_mem_inelig.mp hj b
  have lower := Budget9792.core Budget9792.regular h hc ind
  have base : Bzero 24 D=0 := by omega
  obtain ⟨r,e,valid,sub⟩ := envelope ind
  have hrel : sem_Comp 24 G (relabel e D) := by
    intro x
    rw [relabel_out e h.1 h.2.2 x, hc]
    unfold sem_Edge
    constructor
    · rintro ⟨u,v,huv,hu,hv⟩
      exact ⟨e u,e v,(valid.adj u v).mpr huv,hu,hv⟩
    · rintro ⟨u,v,huv,hu,hv⟩
      exact ⟨e.symm u,e.symm v,(valid.adj _ _).mp (by simpa using huv),
        by simpa using hu,by simpa using hv⟩
  have inc : ineligSet 24 (relabel e D) ⊆ zone r := by
    rw [relabel_ineligSet e h.1]
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact sub i hi

  have eqLen : (relabel e D).length=D.length := by simp only [relabel_length]
  have zero : Bzero 24 (relabel e D)=0 := by rw [relabel_Bzero e h.1,base]
  exact ⟨relabel e D,relabel_strictLive e h,hrel,eqLen,zero,
    allRoots r _ (relabel_strictLive e h) hrel zero (by omega) inc⟩
end Root9792
