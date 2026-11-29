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

namespace Minor21
abbrev V := Fin 21
def neighbors : Array Nat := #[1589248,1085440,77824,155648,282624,565248,114688,1245184,425984,851968,659456,1318912,1046,2092,89,354,708,1416,2832,1569,2179]
def adj (i j : V) : Prop := neighbors[i.val]!.testBit j.val = true
instance (i j : V) : Decidable (adj i j) := by unfold adj; infer_instance
def mems (z : Nat) : Finset V := Finset.univ.filter (fun i=>z.testBit i.val)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem graph : sem_Gr adj := by unfold sem_Gr; decide +kernel
def rootMasks : Array Nat := #[4095,7145,10195,13249,20390,23456,26498,29568,36509,39561,42641,45697,52868,55936,59008,62080,68923,71977,75027,78081,85282,88352,91394,101401,104457,107537,117760,133751,137825,139859,143937,150054,154144,156162,166421,170497,172561,176641,182788,186880,198707,202785,204819,215074,219168,231441,235521,237585,263407,266473,271555,274625,279718,282784,287874,296077,299145,304257,307329,312452,320640,328747,331817,336899,345122,353282,361481,364553,369665,393319,397409,401475,405569,409638,425989,458787,462881,466947,475170,503809,526814,530888,532946,537024,543110,547200,549250,553344,559260,563336,565392,575620,579712,592154,596232,598290,608514,612608,614658,624664,628744,657494,661568,663634,673798,690196,706564,722962,729106,739330,755728,776192,786638,790728,794818,798912,802950,811138,819340,823432,835716,848000,851978,917574,925762,933894,1007618,1050492,1053544,1058640,1061696,1066788,1069856,1074944,1078016,1082908,1085960,1091088,1099268,1107456,1115448,1118504,1123600,1131808,1134880,1139968,1147928,1156112,1180276,1184352,1188432,1192512,1196580,1200672,1212948,1221136,1229316,1241600,1245232,1311852,1314920,1320000,1328164,1344524,1360900,1377320,1380392,1393696,1410056,1434624,1441892,1445984,1458212,1527840,1573212,1577288,1581392,1585472,1589508,1605660,1638680,1642760,1646864,1667328,1671192,1704020,1712208,1736724,1810448,1835084,1839176,1867788,1937416,1966148,1978432,2015236,2093056]
def zone (i : Fin 197) := mems (rootMasks[i.val]!)
def picks : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,183,23,24,25,79,26,111,169,196,27,28,29,30,31,32,33,157,34,35,36,37,38,39,157,157,40,41,42,79,43,44,126,196,45,46,47,79,111,111,196,196,48,49,50,51,52,53,54,121,55,56,57,58,59,121,60,121,61,62,63,79,64,173,65,196,66,67,68,79,169,196,169,196,69,70,71,72,73,173,126,196,74,79,79,79,195,196,196,196,75,76,77,79,78,173,126,196,79,79,79,79,196,196,196,196,80,81,82,83,84,85,86,87,88,89,90,121,91,92,121,121,93,94,95,183,96,97,98,183,99,100,188,196,111,111,196,196,101,102,103,194,104,111,126,196,105,111,188,196,106,111,196,196,107,111,108,196,109,111,126,196,110,111,188,196,111,111,196,196,112,113,114,115,116,121,117,121,118,119,121,121,120,121,121,121,122,192,126,196,126,196,126,196,192,192,196,196,196,196,196,196,123,194,124,194,125,196,126,196,195,196,196,196,195,196,196,196,126,196,126,196,126,196,126,196,196,196,196,196,196,196,196,196,127,128,129,130,131,132,133,134,135,136,137,157,138,157,139,157,140,141,142,183,143,144,145,183,146,192,147,196,169,196,169,196,148,149,150,151,152,153,157,157,154,157,155,157,156,157,157,157,158,173,188,196,173,173,196,196,188,196,188,196,196,196,196,196,159,160,161,194,162,173,169,196,163,192,169,196,164,196,169,196,165,166,169,196,167,173,169,196,168,192,169,196,169,196,169,196,170,171,194,194,172,173,196,196,195,196,196,196,195,196,196,196,173,173,196,196,173,173,196,196,196,196,196,196,196,196,196,196,174,175,176,177,178,183,183,183,179,192,188,196,195,196,196,196,180,181,182,183,183,183,183,183,184,192,188,196,196,196,196,196,185,194,186,194,195,196,196,196,187,196,188,196,195,196,196,196,188,196,188,196,196,196,196,196,188,196,188,196,196,196,196,196,189,190,194,194,195,196,196,196,191,192,196,196,195,196,196,196,192,192,196,196,196,196,196,196,192,192,196,196,196,196,196,196,193,194,194,194,195,196,196,196,195,196,196,196,195,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196]

def pick (i : Fin 512) : Fin 197 := Fin.ofNat 197 (picks[i.val]!)
def ln (k : Fin 9) : V := ⟨12+k.val,by have := k.isLt; omega⟩
def legal (k : Fin 512) (v : V) : Prop :=
  if v.val<12 then ∀ i : Fin 9,k.val.testBit i.val=true → ¬adj v (ln i)
  else k.val.testBit (v.val-12)=true
instance (k : Fin 512) (v : V) : Decidable (legal k v) := by unfold legal; infer_instance
def code (I : Finset V) : Fin 512 :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 9=>decide (ln i ∈ I)))).toFin.cast (by simp)
theorem bit_code (I : Finset V) (i : Fin 9) : (code I).val.testBit i.val = decide (ln i ∈ I) := by
  change (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9=>decide (ln j ∈ I)))).getLsbD i.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
theorem legal_mem {I : Finset V} (stable : ∀ u∈I,∀ v∈I,¬adj u v) {v : V} (hv : v∈I) :
    legal (code I) v := by
  unfold legal
  split_ifs with h
  · intro i on
    rw [bit_code] at on
    exact stable v hv _ (of_decide_eq_true on)
  · let j : Fin 9 := ⟨v.val-12,by have := v.isLt; omega⟩
    have eq : ln j=v := Fin.ext (by dsimp [ln,j]; omega)
    change (code I).val.testBit j.val = true
    rw [bit_code,decide_eq_true_eq,eq]
    exact hv
theorem covers0 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (0*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers1 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (1*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers2 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (2*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers3 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (3*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers4 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (4*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers5 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (5*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers6 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (6*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers7 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (7*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers8 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (8*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers9 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (9*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers10 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (10*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers11 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (11*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers12 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (12*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers13 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (13*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers14 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (14*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers15 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (15*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers16 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (16*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers17 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (17*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers18 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (18*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers19 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (19*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers20 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (20*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers21 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (21*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers22 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (22*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers23 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (23*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers24 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (24*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers25 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (25*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers26 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (26*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers27 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (27*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers28 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (28*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers29 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (29*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers30 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (30*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers31 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (31*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem cover (k : Fin 512) (v : V) : legal k v → v∈zone (pick k) := by
  let hi : Fin 32 := ⟨k.val/16,by have := k.isLt; omega⟩
  let lo : Fin 16 := ⟨k.val%16,by omega⟩
  have eq : Fin.ofNat 512 (hi.val*16+lo.val)=k := by
    apply Fin.ext
    change (k.val/16*16+k.val%16)%512=k.val
    have := k.isLt
    omega
  rw [←eq]
  generalize hi = i
  fin_cases i
  · exact covers0 lo v
  · exact covers1 lo v
  · exact covers2 lo v
  · exact covers3 lo v
  · exact covers4 lo v
  · exact covers5 lo v
  · exact covers6 lo v
  · exact covers7 lo v
  · exact covers8 lo v
  · exact covers9 lo v
  · exact covers10 lo v
  · exact covers11 lo v
  · exact covers12 lo v
  · exact covers13 lo v
  · exact covers14 lo v
  · exact covers15 lo v
  · exact covers16 lo v
  · exact covers17 lo v
  · exact covers18 lo v
  · exact covers19 lo v
  · exact covers20 lo v
  · exact covers21 lo v
  · exact covers22 lo v
  · exact covers23 lo v
  · exact covers24 lo v
  · exact covers25 lo v
  · exact covers26 lo v
  · exact covers27 lo v
  · exact covers28 lo v
  · exact covers29 lo v
  · exact covers30 lo v
  · exact covers31 lo v

theorem covered {D : Dag} (live : StrictLive 21 D) (sem : sem_Comp 21 adj D) :
    ∃ i : Fin 197,ineligSet 21 D ⊆ zone i := by
  let I := ineligSet 21 D
  have stable : ∀ u∈I,∀ v∈I,¬adj u v := by
    intro u hu v hv h
    rcases sem_elig_cover graph live sem h with a|a
    · exact sem_mem_inelig.mp hu a
    · exact sem_mem_inelig.mp hv a
  exact ⟨pick (code I),fun v hv=>cover _ _ (legal_mem stable hv)⟩

def Safe (cap : Nat) (Z : Finset V) :=
  ∀ (D : Dag),StrictLive 21 D → sem_Comp 21 adj D → ineligSet 21 D ⊆ Z →
    Bzero 21 D ≤ cap-4 → 41+Bzero 21 D ≤ D.length+cap ∨ 37 ≤ D.length

theorem fromGood {cap : Nat} {Z : Finset V} (g : Good adj cap Z) : Safe cap Z := by
  intro D live sem sub _
  exact Or.inl (panelBound graph live sem sub g)

theorem fromExact {cap : Nat} {Z : Finset V}
    (same : ∀ (D : Dag),StrictLive 21 D → sem_Comp 21 adj D →
      ineligSet 21 D=Z → Bzero 21 D ≤ cap-4 → 37 ≤ D.length)
    (kids : ∀ v∈Z, Safe cap (Z.erase v)) : Safe cap Z := by
  classical
  intro D live sem sub b
  by_cases eq : ineligSet 21 D=Z
  · exact Or.inr (same D live sem eq b)
  · obtain ⟨v,mem,miss⟩ : ∃v∈Z,v∉ineligSet 21 D := by
      by_contra! all
      exact eq (Finset.Subset.antisymm sub all)
    exact kids v mem D live sem (fun i hi=>Finset.mem_erase.mpr ⟨fun e=>miss (e ▸ hi),sub hi⟩) b

namespace Level6
theorem g0 : Good adj 6 (mems 3771) := by
  have datum : Data adj (mems 3771) (mems 1572864) (mems 24) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g1 : Good adj 6 (mems 4027) := by
  have datum : Data adj (mems 4027) (mems 393216) (mems 35) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4027).erase 8=mems 3771 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g0)
theorem g2 : Good adj 6 (mems 4091) := by
  have datum : Data adj (mems 4091) (mems 114688) (mems 3072) (mems 65536) (fun i : V => if i.val=16 then mems 706564 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4091).erase 6=mems 4027 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g1)
theorem g3 : Good adj 6 (mems 4095) := by
  have datum : Data adj (mems 4095) (mems 77824) (mems 257) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4095).erase 2=mems 4091 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g2)
theorem g4 : Good adj 6 (mems 7145) := by
  have datum : Data adj (mems 7145) (mems 24576) (mems 4992) (mems 24576) (fun i : V => if i.val=13 then mems 312452 else if i.val=14 then mems 565392 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g5 : Good adj 6 (mems 10195) := by
  have datum : Data adj (mems 10195) (mems 20480) (mems 9088) (mems 20480) (fun i : V => if i.val=12 then mems 182788 else if i.val=14 then mems 563336 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g6 : Good adj 6 (mems 13249) := by
  have datum : Data adj (mems 13249) (mems 65536) (mems 12545) (mems 65536) (fun i : V => if i.val=16 then mems 409638 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g7 : Good adj 6 (mems 20390) := by
  have datum : Data adj (mems 20390) (mems 12288) (mems 17280) (mems 12288) (fun i : V => if i.val=12 then mems 172561 else if i.val=13 then mems 299145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g8 : Good adj 6 (mems 23456) := by
  have datum : Data adj (mems 23456) (mems 262144) (mems 20640) (mems 262144) (fun i : V => if i.val=18 then mems 107537 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g9 : Good adj 6 (mems 26498) := by
  have datum : Data adj (mems 26498) (mems 131072) (mems 25090) (mems 131072) (fun i : V => if i.val=17 then mems 104457 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g10 : Good adj 6 (mems 29568) := by
  have datum : Data adj (mems 29568) (mems 0) (mems 29568) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g11 : Good adj 6 (mems 36509) := by
  have datum : Data adj (mems 36509) (mems 12288) (mems 33409) (mems 12288) (fun i : V => if i.val=12 then mems 156162 else if i.val=13 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g12 : Good adj 6 (mems 39561) := by
  have datum : Data adj (mems 39561) (mems 1048576) (mems 37384) (mems 1048576) (fun i : V => if i.val=20 then mems 91394 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g13 : Good adj 6 (mems 42641) := by
  have datum : Data adj (mems 42641) (mems 524288) (mems 41104) (mems 524288) (fun i : V => if i.val=19 then mems 88352 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g14 : Good adj 6 (mems 45697) := by
  have datum : Data adj (mems 45697) (mems 0) (mems 45697) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g15 : Good adj 6 (mems 52868) := by
  have datum : Data adj (mems 52868) (mems 65536) (mems 52224) (mems 65536) (fun i : V => if i.val=16 then mems 397409 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g16 : Good adj 6 (mems 55936) := by
  have datum : Data adj (mems 55936) (mems 0) (mems 55936) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g17 : Good adj 6 (mems 59008) := by
  have datum : Data adj (mems 59008) (mems 0) (mems 59008) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g18 : Good adj 6 (mems 62080) := by
  have datum : Data adj (mems 62080) (mems 0) (mems 62080) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g19 : Good adj 6 (mems 68923) := by
  have datum : Data adj (mems 68923) (mems 20480) (mems 67872) (mems 20480) (fun i : V => if i.val=12 then mems 182788 else if i.val=14 then mems 537024 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g20 : Good adj 6 (mems 71977) := by
  have datum : Data adj (mems 71977) (mems 8192) (mems 69889) (mems 8192) (fun i : V => if i.val=13 then mems 312452 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g21 : Good adj 6 (mems 75027) := by
  have datum : Data adj (mems 75027) (mems 4096) (mems 73985) (mems 4096) (fun i : V => if i.val=12 then mems 182788 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g22 : Good adj 6 (mems 78081) := by
  have datum : Data adj (mems 78081) (mems 0) (mems 78081) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g23 : Good adj 6 (mems 85282) := by
  have datum : Data adj (mems 85282) (mems 32768) (mems 84992) (mems 32768) (fun i : V => if i.val=15 then mems 143937 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g24 : Good adj 6 (mems 88352) := by
  have datum : Data adj (mems 88352) (mems 0) (mems 88352) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g25 : Good adj 6 (mems 91394) := by
  have datum : Data adj (mems 91394) (mems 0) (mems 91394) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g26 : Good adj 6 (mems 101401) := by
  have datum : Data adj (mems 101401) (mems 16384) (mems 101376) (mems 16384) (fun i : V => if i.val=14 then mems 537024 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g27 : Good adj 6 (mems 104457) := by
  have datum : Data adj (mems 104457) (mems 0) (mems 104457) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g28 : Good adj 6 (mems 107537) := by
  have datum : Data adj (mems 107537) (mems 0) (mems 107537) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g29 : Good adj 6 (mems 117760) := by
  have datum : Data adj (mems 117760) (mems 0) (mems 117760) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g30 : Good adj 6 (mems 133751) := by
  have datum : Data adj (mems 133751) (mems 12288) (mems 131649) (mems 12288) (fun i : V => if i.val=12 then mems 59008 else if i.val=13 then mems 299145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g31 : Good adj 6 (mems 137825) := by
  have datum : Data adj (mems 137825) (mems 524288) (mems 137280) (mems 524288) (fun i : V => if i.val=19 then mems 91394 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g32 : Good adj 6 (mems 139859) := by
  have datum : Data adj (mems 139859) (mems 16384) (mems 139778) (mems 16384) (fun i : V => if i.val=14 then mems 563336 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g33 : Good adj 6 (mems 143937) := by
  have datum : Data adj (mems 143937) (mems 0) (mems 143937) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g34 : Good adj 6 (mems 150054) := by
  have datum : Data adj (mems 150054) (mems 8192) (mems 147970) (mems 8192) (fun i : V => if i.val=13 then mems 299145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g35 : Good adj 6 (mems 154144) := by
  have datum : Data adj (mems 154144) (mems 0) (mems 154144) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g36 : Good adj 6 (mems 156162) := by
  have datum : Data adj (mems 156162) (mems 0) (mems 156162) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g37 : Good adj 6 (mems 166421) := by
  have datum : Data adj (mems 166421) (mems 262144) (mems 163845) (mems 262144) (fun i : V => if i.val=18 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g38 : Good adj 6 (mems 170497) := by
  have datum : Data adj (mems 170497) (mems 0) (mems 170497) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g39 : Good adj 6 (mems 172561) := by
  have datum : Data adj (mems 172561) (mems 0) (mems 172561) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g40 : Good adj 6 (mems 176641) := by
  have datum : Data adj (mems 176641) (mems 0) (mems 176641) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g41 : Good adj 6 (mems 182788) := by
  have datum : Data adj (mems 182788) (mems 0) (mems 182788) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g42 : Good adj 6 (mems 186880) := by
  have datum : Data adj (mems 186880) (mems 0) (mems 186880) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g43 : Good adj 6 (mems 198707) := by
  have datum : Data adj (mems 198707) (mems 1048576) (mems 196656) (mems 1048576) (fun i : V => if i.val=20 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g44 : Good adj 6 (mems 202785) := by
  have datum : Data adj (mems 202785) (mems 0) (mems 202785) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g45 : Good adj 6 (mems 204819) := by
  have datum : Data adj (mems 204819) (mems 0) (mems 204819) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g46 : Good adj 6 (mems 215074) := by
  have datum : Data adj (mems 215074) (mems 0) (mems 215074) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g47 : Good adj 6 (mems 219168) := by
  have datum : Data adj (mems 219168) (mems 0) (mems 219168) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g48 : Good adj 6 (mems 231441) := by
  have datum : Data adj (mems 231441) (mems 0) (mems 231441) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g49 : Good adj 6 (mems 235521) := by
  have datum : Data adj (mems 235521) (mems 0) (mems 235521) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g50 : Good adj 6 (mems 237585) := by
  have datum : Data adj (mems 237585) (mems 0) (mems 237585) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g51 : Good adj 6 (mems 263407) := by
  have datum : Data adj (mems 263407) (mems 12288) (mems 262337) (mems 12288) (fun i : V => if i.val=12 then mems 172561 else if i.val=13 then mems 55936 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g52 : Good adj 6 (mems 266473) := by
  have datum : Data adj (mems 266473) (mems 16384) (mems 266400) (mems 16384) (fun i : V => if i.val=14 then mems 565392 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g53 : Good adj 6 (mems 271555) := by
  have datum : Data adj (mems 271555) (mems 1048576) (mems 271424) (mems 1048576) (fun i : V => if i.val=20 then mems 88352 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g54 : Good adj 6 (mems 274625) := by
  have datum : Data adj (mems 274625) (mems 0) (mems 274625) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g55 : Good adj 6 (mems 279718) := by
  have datum : Data adj (mems 279718) (mems 4096) (mems 278688) (mems 4096) (fun i : V => if i.val=12 then mems 172561 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g56 : Good adj 6 (mems 282784) := by
  have datum : Data adj (mems 282784) (mems 0) (mems 282784) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g57 : Good adj 6 (mems 287874) := by
  have datum : Data adj (mems 287874) (mems 0) (mems 287874) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g58 : Good adj 6 (mems 296077) := by
  have datum : Data adj (mems 296077) (mems 131072) (mems 294917) (mems 131072) (fun i : V => if i.val=17 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g59 : Good adj 6 (mems 299145) := by
  have datum : Data adj (mems 299145) (mems 0) (mems 299145) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g60 : Good adj 6 (mems 304257) := by
  have datum : Data adj (mems 304257) (mems 0) (mems 304257) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g61 : Good adj 6 (mems 307329) := by
  have datum : Data adj (mems 307329) (mems 0) (mems 307329) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g62 : Good adj 6 (mems 312452) := by
  have datum : Data adj (mems 312452) (mems 0) (mems 312452) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g63 : Good adj 6 (mems 320640) := by
  have datum : Data adj (mems 320640) (mems 0) (mems 320640) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g64 : Good adj 6 (mems 328747) := by
  have datum : Data adj (mems 328747) (mems 524288) (mems 327690) (mems 524288) (fun i : V => if i.val=19 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g65 : Good adj 6 (mems 331817) := by
  have datum : Data adj (mems 331817) (mems 0) (mems 331817) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g66 : Good adj 6 (mems 336899) := by
  have datum : Data adj (mems 336899) (mems 0) (mems 336899) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g67 : Good adj 6 (mems 345122) := by
  have datum : Data adj (mems 345122) (mems 0) (mems 345122) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g68 : Good adj 6 (mems 353282) := by
  have datum : Data adj (mems 353282) (mems 0) (mems 353282) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g69 : Good adj 6 (mems 361481) := by
  have datum : Data adj (mems 361481) (mems 0) (mems 361481) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g70 : Good adj 6 (mems 364553) := by
  have datum : Data adj (mems 364553) (mems 0) (mems 364553) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g71 : Good adj 6 (mems 369665) := by
  have datum : Data adj (mems 369665) (mems 0) (mems 369665) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g72 : Good adj 6 (mems 393319) := by
  have datum : Data adj (mems 393319) (mems 32768) (mems 393221) (mems 32768) (fun i : V => if i.val=15 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g73 : Good adj 6 (mems 397409) := by
  have datum : Data adj (mems 397409) (mems 0) (mems 397409) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g74 : Good adj 6 (mems 401475) := by
  have datum : Data adj (mems 401475) (mems 0) (mems 401475) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g75 : Good adj 6 (mems 405569) := by
  have datum : Data adj (mems 405569) (mems 0) (mems 405569) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g76 : Good adj 6 (mems 409638) := by
  have datum : Data adj (mems 409638) (mems 0) (mems 409638) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g77 : Good adj 6 (mems 425989) := by
  have datum : Data adj (mems 425989) (mems 0) (mems 425989) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g78 : Good adj 6 (mems 458787) := by
  have datum : Data adj (mems 458787) (mems 0) (mems 458787) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g79 : Good adj 6 (mems 462881) := by
  have datum : Data adj (mems 462881) (mems 0) (mems 462881) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g80 : Good adj 6 (mems 466947) := by
  have datum : Data adj (mems 466947) (mems 0) (mems 466947) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g81 : Good adj 6 (mems 475170) := by
  have datum : Data adj (mems 475170) (mems 0) (mems 475170) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g82 : Good adj 6 (mems 503809) := by
  have datum : Data adj (mems 503809) (mems 4) (mems 425985) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g83 : Good adj 6 (mems 526814) := by
  have datum : Data adj (mems 526814) (mems 12288) (mems 524736) (mems 12288) (fun i : V => if i.val=12 then mems 59008 else if i.val=13 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g84 : Good adj 6 (mems 530888) := by
  have datum : Data adj (mems 530888) (mems 131072) (mems 530496) (mems 131072) (fun i : V => if i.val=17 then mems 107537 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g85 : Good adj 6 (mems 532946) := by
  have datum : Data adj (mems 532946) (mems 32768) (mems 532624) (mems 32768) (fun i : V => if i.val=15 then mems 154144 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g86 : Good adj 6 (mems 537024) := by
  have datum : Data adj (mems 537024) (mems 0) (mems 537024) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g87 : Good adj 6 (mems 543110) := by
  have datum : Data adj (mems 543110) (mems 1048576) (mems 540932) (mems 1048576) (fun i : V => if i.val=20 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g88 : Good adj 6 (mems 547200) := by
  have datum : Data adj (mems 547200) (mems 0) (mems 547200) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g89 : Good adj 6 (mems 549250) := by
  have datum : Data adj (mems 549250) (mems 0) (mems 549250) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g90 : Good adj 6 (mems 553344) := by
  have datum : Data adj (mems 553344) (mems 0) (mems 553344) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g91 : Good adj 6 (mems 559260) := by
  have datum : Data adj (mems 559260) (mems 8192) (mems 557200) (mems 8192) (fun i : V => if i.val=13 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g92 : Good adj 6 (mems 563336) := by
  have datum : Data adj (mems 563336) (mems 0) (mems 563336) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g93 : Good adj 6 (mems 565392) := by
  have datum : Data adj (mems 565392) (mems 0) (mems 565392) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g94 : Good adj 6 (mems 575620) := by
  have datum : Data adj (mems 575620) (mems 0) (mems 575620) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g95 : Good adj 6 (mems 579712) := by
  have datum : Data adj (mems 579712) (mems 0) (mems 579712) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g96 : Good adj 6 (mems 592154) := by
  have datum : Data adj (mems 592154) (mems 262144) (mems 589834) (mems 262144) (fun i : V => if i.val=18 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g97 : Good adj 6 (mems 596232) := by
  have datum : Data adj (mems 596232) (mems 0) (mems 596232) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g98 : Good adj 6 (mems 598290) := by
  have datum : Data adj (mems 598290) (mems 0) (mems 598290) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g99 : Good adj 6 (mems 608514) := by
  have datum : Data adj (mems 608514) (mems 0) (mems 608514) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g100 : Good adj 6 (mems 612608) := by
  have datum : Data adj (mems 612608) (mems 0) (mems 612608) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g101 : Good adj 6 (mems 614658) := by
  have datum : Data adj (mems 614658) (mems 0) (mems 614658) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g102 : Good adj 6 (mems 624664) := by
  have datum : Data adj (mems 624664) (mems 0) (mems 624664) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g103 : Good adj 6 (mems 628744) := by
  have datum : Data adj (mems 628744) (mems 0) (mems 628744) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g104 : Good adj 6 (mems 657494) := by
  have datum : Data adj (mems 657494) (mems 4096) (mems 657472) (mems 4096) (fun i : V => if i.val=12 then mems 59008 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g105 : Good adj 6 (mems 661568) := by
  have datum : Data adj (mems 661568) (mems 0) (mems 661568) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g106 : Good adj 6 (mems 663634) := by
  have datum : Data adj (mems 663634) (mems 0) (mems 663634) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g107 : Good adj 6 (mems 673798) := by
  have datum : Data adj (mems 673798) (mems 0) (mems 673798) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g108 : Good adj 6 (mems 690196) := by
  have datum : Data adj (mems 690196) (mems 0) (mems 690196) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g109 : Good adj 6 (mems 706564) := by
  have datum : Data adj (mems 706564) (mems 0) (mems 706564) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g110 : Good adj 6 (mems 722962) := by
  have datum : Data adj (mems 722962) (mems 0) (mems 722962) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g111 : Good adj 6 (mems 729106) := by
  have datum : Data adj (mems 729106) (mems 0) (mems 729106) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g112 : Good adj 6 (mems 739330) := by
  have datum : Data adj (mems 739330) (mems 0) (mems 739330) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g113 : Good adj 6 (mems 755728) := by
  have datum : Data adj (mems 755728) (mems 0) (mems 755728) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g114 : Good adj 6 (mems 776192) := by
  have datum : Data adj (mems 776192) (mems 64) (mems 661504) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g115 : Good adj 6 (mems 786638) := by
  have datum : Data adj (mems 786638) (mems 65536) (mems 786442) (mems 65536) (fun i : V => if i.val=16 then mems 154144 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g116 : Good adj 6 (mems 790728) := by
  have datum : Data adj (mems 790728) (mems 0) (mems 790728) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g117 : Good adj 6 (mems 794818) := by
  have datum : Data adj (mems 794818) (mems 0) (mems 794818) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g118 : Good adj 6 (mems 798912) := by
  have datum : Data adj (mems 798912) (mems 0) (mems 798912) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g119 : Good adj 6 (mems 802950) := by
  have datum : Data adj (mems 802950) (mems 0) (mems 802950) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g120 : Good adj 6 (mems 811138) := by
  have datum : Data adj (mems 811138) (mems 0) (mems 811138) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g121 : Good adj 6 (mems 819340) := by
  have datum : Data adj (mems 819340) (mems 0) (mems 819340) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g122 : Good adj 6 (mems 823432) := by
  have datum : Data adj (mems 823432) (mems 0) (mems 823432) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g123 : Good adj 6 (mems 835716) := by
  have datum : Data adj (mems 835716) (mems 0) (mems 835716) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g124 : Good adj 6 (mems 848000) := by
  have datum : Data adj (mems 848000) (mems 16) (mems 565376) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g125 : Good adj 6 (mems 851978) := by
  have datum : Data adj (mems 851978) (mems 0) (mems 851978) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g126 : Good adj 6 (mems 917574) := by
  have datum : Data adj (mems 917574) (mems 0) (mems 917574) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g127 : Good adj 6 (mems 925762) := by
  have datum : Data adj (mems 925762) (mems 0) (mems 925762) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g128 : Good adj 6 (mems 933894) := by
  have datum : Data adj (mems 933894) (mems 0) (mems 933894) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g129 : Good adj 6 (mems 1007618) := by
  have datum : Data adj (mems 1007618) (mems 8) (mems 851970) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g130 : Good adj 6 (mems 1050492) := by
  have datum : Data adj (mems 1050492) (mems 12288) (mems 1049408) (mems 12288) (fun i : V => if i.val=12 then mems 156162 else if i.val=13 then mems 55936 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g131 : Good adj 6 (mems 1053544) := by
  have datum : Data adj (mems 1053544) (mems 32768) (mems 1053192) (mems 32768) (fun i : V => if i.val=15 then mems 156162 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g132 : Good adj 6 (mems 1058640) := by
  have datum : Data adj (mems 1058640) (mems 262144) (mems 1057856) (mems 262144) (fun i : V => if i.val=18 then mems 104457 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g133 : Good adj 6 (mems 1061696) := by
  have datum : Data adj (mems 1061696) (mems 0) (mems 1061696) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g134 : Good adj 6 (mems 1066788) := by
  have datum : Data adj (mems 1066788) (mems 524288) (mems 1065220) (mems 524288) (fun i : V => if i.val=19 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g135 : Good adj 6 (mems 1069856) := by
  have datum : Data adj (mems 1069856) (mems 0) (mems 1069856) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g136 : Good adj 6 (mems 1074944) := by
  have datum : Data adj (mems 1074944) (mems 0) (mems 1074944) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g137 : Good adj 6 (mems 1078016) := by
  have datum : Data adj (mems 1078016) (mems 0) (mems 1078016) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g138 : Good adj 6 (mems 1082908) := by
  have datum : Data adj (mems 1082908) (mems 4096) (mems 1081864) (mems 4096) (fun i : V => if i.val=12 then mems 156162 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g139 : Good adj 6 (mems 1085960) := by
  have datum : Data adj (mems 1085960) (mems 0) (mems 1085960) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g140 : Good adj 6 (mems 1091088) := by
  have datum : Data adj (mems 1091088) (mems 0) (mems 1091088) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g141 : Good adj 6 (mems 1099268) := by
  have datum : Data adj (mems 1099268) (mems 0) (mems 1099268) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g142 : Good adj 6 (mems 1107456) := by
  have datum : Data adj (mems 1107456) (mems 0) (mems 1107456) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g143 : Good adj 6 (mems 1115448) := by
  have datum : Data adj (mems 1115448) (mems 131072) (mems 1114160) (mems 131072) (fun i : V => if i.val=17 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g144 : Good adj 6 (mems 1118504) := by
  have datum : Data adj (mems 1118504) (mems 0) (mems 1118504) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g145 : Good adj 6 (mems 1123600) := by
  have datum : Data adj (mems 1123600) (mems 0) (mems 1123600) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g146 : Good adj 6 (mems 1131808) := by
  have datum : Data adj (mems 1131808) (mems 0) (mems 1131808) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g147 : Good adj 6 (mems 1134880) := by
  have datum : Data adj (mems 1134880) (mems 0) (mems 1134880) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g148 : Good adj 6 (mems 1139968) := by
  have datum : Data adj (mems 1139968) (mems 0) (mems 1139968) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g149 : Good adj 6 (mems 1147928) := by
  have datum : Data adj (mems 1147928) (mems 0) (mems 1147928) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g150 : Good adj 6 (mems 1156112) := by
  have datum : Data adj (mems 1156112) (mems 0) (mems 1156112) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g151 : Good adj 6 (mems 1180276) := by
  have datum : Data adj (mems 1180276) (mems 65536) (mems 1179696) (mems 65536) (fun i : V => if i.val=16 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g152 : Good adj 6 (mems 1184352) := by
  have datum : Data adj (mems 1184352) (mems 0) (mems 1184352) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g153 : Good adj 6 (mems 1188432) := by
  have datum : Data adj (mems 1188432) (mems 0) (mems 1188432) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g154 : Good adj 6 (mems 1192512) := by
  have datum : Data adj (mems 1192512) (mems 0) (mems 1192512) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g155 : Good adj 6 (mems 1196580) := by
  have datum : Data adj (mems 1196580) (mems 0) (mems 1196580) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g156 : Good adj 6 (mems 1200672) := by
  have datum : Data adj (mems 1200672) (mems 0) (mems 1200672) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g157 : Good adj 6 (mems 1212948) := by
  have datum : Data adj (mems 1212948) (mems 0) (mems 1212948) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g158 : Good adj 6 (mems 1221136) := by
  have datum : Data adj (mems 1221136) (mems 0) (mems 1221136) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g159 : Good adj 6 (mems 1229316) := by
  have datum : Data adj (mems 1229316) (mems 0) (mems 1229316) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g160 : Good adj 6 (mems 1241600) := by
  have datum : Data adj (mems 1241600) (mems 2) (mems 156160) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g161 : Good adj 6 (mems 1245232) := by
  have datum : Data adj (mems 1245232) (mems 0) (mems 1245232) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g162 : Good adj 6 (mems 1311852) := by
  have datum : Data adj (mems 1311852) (mems 8192) (mems 1311808) (mems 8192) (fun i : V => if i.val=13 then mems 55936 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g163 : Good adj 6 (mems 1314920) := by
  have datum : Data adj (mems 1314920) (mems 0) (mems 1314920) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g164 : Good adj 6 (mems 1320000) := by
  have datum : Data adj (mems 1320000) (mems 0) (mems 1320000) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g165 : Good adj 6 (mems 1328164) := by
  have datum : Data adj (mems 1328164) (mems 0) (mems 1328164) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g166 : Good adj 6 (mems 1344524) := by
  have datum : Data adj (mems 1344524) (mems 0) (mems 1344524) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g167 : Good adj 6 (mems 1360900) := by
  have datum : Data adj (mems 1360900) (mems 0) (mems 1360900) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g168 : Good adj 6 (mems 1377320) := by
  have datum : Data adj (mems 1377320) (mems 0) (mems 1377320) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g169 : Good adj 6 (mems 1380392) := by
  have datum : Data adj (mems 1380392) (mems 0) (mems 1380392) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g170 : Good adj 6 (mems 1393696) := by
  have datum : Data adj (mems 1393696) (mems 0) (mems 1393696) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g171 : Good adj 6 (mems 1410056) := by
  have datum : Data adj (mems 1410056) (mems 0) (mems 1410056) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g172 : Good adj 6 (mems 1434624) := by
  have datum : Data adj (mems 1434624) (mems 64) (mems 1319936) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g173 : Good adj 6 (mems 1441892) := by
  have datum : Data adj (mems 1441892) (mems 0) (mems 1441892) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g174 : Good adj 6 (mems 1445984) := by
  have datum : Data adj (mems 1445984) (mems 0) (mems 1445984) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g175 : Good adj 6 (mems 1458212) := by
  have datum : Data adj (mems 1458212) (mems 0) (mems 1458212) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g176 : Good adj 6 (mems 1527840) := by
  have datum : Data adj (mems 1527840) (mems 16) (mems 1245216) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g177 : Good adj 6 (mems 1573212) := by
  have datum : Data adj (mems 1573212) (mems 16384) (mems 1573124) (mems 16384) (fun i : V => if i.val=14 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g178 : Good adj 6 (mems 1577288) := by
  have datum : Data adj (mems 1577288) (mems 0) (mems 1577288) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g179 : Good adj 6 (mems 1581392) := by
  have datum : Data adj (mems 1581392) (mems 0) (mems 1581392) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g180 : Good adj 6 (mems 1585472) := by
  have datum : Data adj (mems 1585472) (mems 0) (mems 1585472) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g181 : Good adj 6 (mems 1589508) := by
  have datum : Data adj (mems 1589508) (mems 0) (mems 1589508) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g182 : Good adj 6 (mems 1605660) := by
  have datum : Data adj (mems 1605660) (mems 0) (mems 1605660) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g183 : Good adj 6 (mems 1638680) := by
  have datum : Data adj (mems 1638680) (mems 0) (mems 1638680) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g184 : Good adj 6 (mems 1642760) := by
  have datum : Data adj (mems 1642760) (mems 0) (mems 1642760) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g185 : Good adj 6 (mems 1646864) := by
  have datum : Data adj (mems 1646864) (mems 0) (mems 1646864) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g186 : Good adj 6 (mems 1667328) := by
  have datum : Data adj (mems 1667328) (mems 1) (mems 78080) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g187 : Good adj 6 (mems 1671192) := by
  have datum : Data adj (mems 1671192) (mems 0) (mems 1671192) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g188 : Good adj 6 (mems 1704020) := by
  have datum : Data adj (mems 1704020) (mems 0) (mems 1704020) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g189 : Good adj 6 (mems 1712208) := by
  have datum : Data adj (mems 1712208) (mems 0) (mems 1712208) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g190 : Good adj 6 (mems 1736724) := by
  have datum : Data adj (mems 1736724) (mems 0) (mems 1736724) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g191 : Good adj 6 (mems 1810448) := by
  have datum : Data adj (mems 1810448) (mems 32) (mems 1245200) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g192 : Good adj 6 (mems 1835084) := by
  have datum : Data adj (mems 1835084) (mems 0) (mems 1835084) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g193 : Good adj 6 (mems 1839176) := by
  have datum : Data adj (mems 1839176) (mems 0) (mems 1839176) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g194 : Good adj 6 (mems 1867788) := by
  have datum : Data adj (mems 1867788) (mems 0) (mems 1867788) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g195 : Good adj 6 (mems 1937416) := by
  have datum : Data adj (mems 1937416) (mems 2) (mems 851976) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g196 : Good adj 6 (mems 1966148) := by
  have datum : Data adj (mems 1966148) (mems 0) (mems 1966148) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g197 : Good adj 6 (mems 1978432) := by
  have datum : Data adj (mems 1978432) (mems 1024) (mems 1318976) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g198 : Good adj 6 (mems 2015236) := by
  have datum : Data adj (mems 2015236) (mems 1) (mems 425988) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g199 : Good adj 6 (mems 1036288) := by
  have datum : Data adj (mems 1036288) (mems 16) (mems 753664) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g200 : Good adj 6 (mems 1044480) := by
  have datum : Data adj (mems 1044480) (mems 12) (mems 819200) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1044480).erase 13=mems 1036288 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g199)
theorem g201 : Good adj 6 (mems 2093056) := by
  have datum : Data adj (mems 2093056) (mems 131) (mems 270336) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2093056).erase 20=mems 1044480 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g200)
theorem rootsSafe (i : Fin 197) : Safe 6 (zone i) := by
  fin_cases i
  · exact (fromGood g3)
  · exact (fromGood g4)
  · exact (fromGood g5)
  · exact (fromGood g6)
  · exact (fromGood g7)
  · exact (fromGood g8)
  · exact (fromGood g9)
  · exact (fromGood g10)
  · exact (fromGood g11)
  · exact (fromGood g12)
  · exact (fromGood g13)
  · exact (fromGood g14)
  · exact (fromGood g15)
  · exact (fromGood g16)
  · exact (fromGood g17)
  · exact (fromGood g18)
  · exact (fromGood g19)
  · exact (fromGood g20)
  · exact (fromGood g21)
  · exact (fromGood g22)
  · exact (fromGood g23)
  · exact (fromGood g24)
  · exact (fromGood g25)
  · exact (fromGood g26)
  · exact (fromGood g27)
  · exact (fromGood g28)
  · exact (fromGood g29)
  · exact (fromGood g30)
  · exact (fromGood g31)
  · exact (fromGood g32)
  · exact (fromGood g33)
  · exact (fromGood g34)
  · exact (fromGood g35)
  · exact (fromGood g36)
  · exact (fromGood g37)
  · exact (fromGood g38)
  · exact (fromGood g39)
  · exact (fromGood g40)
  · exact (fromGood g41)
  · exact (fromGood g42)
  · exact (fromGood g43)
  · exact (fromGood g44)
  · exact (fromGood g45)
  · exact (fromGood g46)
  · exact (fromGood g47)
  · exact (fromGood g48)
  · exact (fromGood g49)
  · exact (fromGood g50)
  · exact (fromGood g51)
  · exact (fromGood g52)
  · exact (fromGood g53)
  · exact (fromGood g54)
  · exact (fromGood g55)
  · exact (fromGood g56)
  · exact (fromGood g57)
  · exact (fromGood g58)
  · exact (fromGood g59)
  · exact (fromGood g60)
  · exact (fromGood g61)
  · exact (fromGood g62)
  · exact (fromGood g63)
  · exact (fromGood g64)
  · exact (fromGood g65)
  · exact (fromGood g66)
  · exact (fromGood g67)
  · exact (fromGood g68)
  · exact (fromGood g69)
  · exact (fromGood g70)
  · exact (fromGood g71)
  · exact (fromGood g72)
  · exact (fromGood g73)
  · exact (fromGood g74)
  · exact (fromGood g75)
  · exact (fromGood g76)
  · exact (fromGood g77)
  · exact (fromGood g78)
  · exact (fromGood g79)
  · exact (fromGood g80)
  · exact (fromGood g81)
  · exact (fromGood g82)
  · exact (fromGood g83)
  · exact (fromGood g84)
  · exact (fromGood g85)
  · exact (fromGood g86)
  · exact (fromGood g87)
  · exact (fromGood g88)
  · exact (fromGood g89)
  · exact (fromGood g90)
  · exact (fromGood g91)
  · exact (fromGood g92)
  · exact (fromGood g93)
  · exact (fromGood g94)
  · exact (fromGood g95)
  · exact (fromGood g96)
  · exact (fromGood g97)
  · exact (fromGood g98)
  · exact (fromGood g99)
  · exact (fromGood g100)
  · exact (fromGood g101)
  · exact (fromGood g102)
  · exact (fromGood g103)
  · exact (fromGood g104)
  · exact (fromGood g105)
  · exact (fromGood g106)
  · exact (fromGood g107)
  · exact (fromGood g108)
  · exact (fromGood g109)
  · exact (fromGood g110)
  · exact (fromGood g111)
  · exact (fromGood g112)
  · exact (fromGood g113)
  · exact (fromGood g114)
  · exact (fromGood g115)
  · exact (fromGood g116)
  · exact (fromGood g117)
  · exact (fromGood g118)
  · exact (fromGood g119)
  · exact (fromGood g120)
  · exact (fromGood g121)
  · exact (fromGood g122)
  · exact (fromGood g123)
  · exact (fromGood g124)
  · exact (fromGood g125)
  · exact (fromGood g126)
  · exact (fromGood g127)
  · exact (fromGood g128)
  · exact (fromGood g129)
  · exact (fromGood g130)
  · exact (fromGood g131)
  · exact (fromGood g132)
  · exact (fromGood g133)
  · exact (fromGood g134)
  · exact (fromGood g135)
  · exact (fromGood g136)
  · exact (fromGood g137)
  · exact (fromGood g138)
  · exact (fromGood g139)
  · exact (fromGood g140)
  · exact (fromGood g141)
  · exact (fromGood g142)
  · exact (fromGood g143)
  · exact (fromGood g144)
  · exact (fromGood g145)
  · exact (fromGood g146)
  · exact (fromGood g147)
  · exact (fromGood g148)
  · exact (fromGood g149)
  · exact (fromGood g150)
  · exact (fromGood g151)
  · exact (fromGood g152)
  · exact (fromGood g153)
  · exact (fromGood g154)
  · exact (fromGood g155)
  · exact (fromGood g156)
  · exact (fromGood g157)
  · exact (fromGood g158)
  · exact (fromGood g159)
  · exact (fromGood g160)
  · exact (fromGood g161)
  · exact (fromGood g162)
  · exact (fromGood g163)
  · exact (fromGood g164)
  · exact (fromGood g165)
  · exact (fromGood g166)
  · exact (fromGood g167)
  · exact (fromGood g168)
  · exact (fromGood g169)
  · exact (fromGood g170)
  · exact (fromGood g171)
  · exact (fromGood g172)
  · exact (fromGood g173)
  · exact (fromGood g174)
  · exact (fromGood g175)
  · exact (fromGood g176)
  · exact (fromGood g177)
  · exact (fromGood g178)
  · exact (fromGood g179)
  · exact (fromGood g180)
  · exact (fromGood g181)
  · exact (fromGood g182)
  · exact (fromGood g183)
  · exact (fromGood g184)
  · exact (fromGood g185)
  · exact (fromGood g186)
  · exact (fromGood g187)
  · exact (fromGood g188)
  · exact (fromGood g189)
  · exact (fromGood g190)
  · exact (fromGood g191)
  · exact (fromGood g192)
  · exact (fromGood g193)
  · exact (fromGood g194)
  · exact (fromGood g195)
  · exact (fromGood g196)
  · exact (fromGood g197)
  · exact (fromGood g198)
  · exact (fromGood g201)
end Level6
namespace Level5
theorem g0 : Good adj 5 (mems 3818) := by
  have datum : Data adj (mems 3818) (mems 40960) (mems 1664) (mems 40960) (fun i : V => if i.val=13 then mems 312452 else if i.val=15 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g1 : Good adj 5 (mems 3834) := by
  have datum : Data adj (mems 3834) (mems 20480) (mems 2720) (mems 20480) (fun i : V => if i.val=12 then mems 182788 else if i.val=14 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3834).erase 4=mems 3818 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g0)
theorem g2 : Good adj 5 (mems 4090) := by
  have datum : Data adj (mems 4090) (mems 425984) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4090).erase 8=mems 3834 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g1)
theorem g3 : Good adj 5 (mems 4094) := by
  have datum : Data adj (mems 4094) (mems 77824) (mems 256) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4094).erase 2=mems 4090 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g2)
theorem g4 : Good adj 5 (mems 3569) := by
  have datum : Data adj (mems 3569) (mems 49152) (mems 3200) (mems 49152) (fun i : V => if i.val=14 then mems 563336 else if i.val=15 then mems 156162 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g5 : Good adj 5 (mems 3573) := by
  have datum : Data adj (mems 3573) (mems 12288) (mems 449) (mems 12288) (fun i : V => if i.val=12 then mems 156162 else if i.val=13 then mems 299145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3573).erase 2=mems 3569 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g4)
theorem g6 : Good adj 5 (mems 4085) := by
  have datum : Data adj (mems 4085) (mems 851968) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4085).erase 9=mems 3573 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 datum (by decide +kernel) (eq.symm ▸ g5)
theorem g7 : Good adj 5 (mems 4093) := by
  have datum : Data adj (mems 4093) (mems 155648) (mems 512) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4093).erase 3=mems 4085 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g6)
theorem g8 : Good adj 5 (mems 3770) := by
  have datum : Data adj (mems 3770) (mems 135168) (mems 2592) (mems 135168) (fun i : V => if i.val=12 then mems 182788 else if i.val=17 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g9 : Good adj 5 (mems 3771) := by
  have datum : Data adj (mems 3771) (mems 1572864) (mems 24) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3771).erase 0=mems 3770 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 datum (by decide +kernel) (eq.symm ▸ g8)
theorem g10 : Good adj 5 (mems 4027) := by
  have datum : Data adj (mems 4027) (mems 425984) (mems 1) (mems 32768) (fun i : V => if i.val=15 then mems 405569 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4027).erase 8=mems 3771 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g9)
theorem g11 : Good adj 5 (mems 4091) := by
  have datum : Data adj (mems 4091) (mems 114688) (mems 3072) (mems 65536) (fun i : V => if i.val=16 then mems 706564 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4091).erase 6=mems 4027 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g10)
theorem g12 : Good adj 5 (mems 4087) := by
  have datum : Data adj (mems 4087) (mems 1085440) (mems 512) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4087).erase 1=mems 4085 := by decide +kernel
  exact .pivot _ _ _ _ _ 1 datum (by decide +kernel) (eq.symm ▸ g6)
theorem g13 : Good adj 5 (mems 3915) := by
  have datum : Data adj (mems 3915) (mems 49152) (mems 3584) (mems 49152) (fun i : V => if i.val=14 then mems 565392 else if i.val=15 then mems 154144 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g14 : Good adj 5 (mems 3919) := by
  have datum : Data adj (mems 3919) (mems 12288) (mems 833) (mems 12288) (fun i : V => if i.val=12 then mems 172561 else if i.val=13 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3919).erase 2=mems 3915 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g13)
theorem g15 : Good adj 5 (mems 4047) := by
  have datum : Data adj (mems 4047) (mems 1245184) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4047).erase 7=mems 3919 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 datum (by decide +kernel) (eq.symm ▸ g14)
theorem g16 : Good adj 5 (mems 4079) := by
  have datum : Data adj (mems 4079) (mems 565248) (mems 128) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4079).erase 5=mems 4047 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g15)
theorem g17 : Good adj 5 (mems 4063) := by
  have datum : Data adj (mems 4063) (mems 282624) (mems 128) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4063).erase 4=mems 4047 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g15)
theorem g18 : Good adj 5 (mems 4031) := by
  have datum : Data adj (mems 4031) (mems 77824) (mems 257) (mems 65536) (fun i : V => if i.val=16 then mems 405569 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4031).erase 2=mems 4027 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g10)
theorem g19 : Good adj 5 (mems 3387) := by
  have datum : Data adj (mems 3387) (mems 20480) (mems 2336) (mems 20480) (fun i : V => if i.val=12 then mems 182788 else if i.val=14 then mems 537024 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g20 : Good adj 5 (mems 3899) := by
  have datum : Data adj (mems 3899) (mems 786432) (mems 10) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3899).erase 9=mems 3387 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 datum (by decide +kernel) (eq.symm ▸ g19)
theorem g21 : Good adj 5 (mems 3963) := by
  have datum : Data adj (mems 3963) (mems 114688) (mems 3072) (mems 65536) (fun i : V => if i.val=16 then mems 312452 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3963).erase 6=mems 3899 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g20)
theorem g22 : Good adj 5 (mems 3967) := by
  have datum : Data adj (mems 3967) (mems 77824) (mems 257) (mems 65536) (fun i : V => if i.val=16 then mems 307329 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3967).erase 2=mems 3963 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g21)
theorem g23 : Good adj 5 (mems 3835) := by
  have datum : Data adj (mems 3835) (mems 1589248) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3835).erase 0=mems 3834 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 datum (by decide +kernel) (eq.symm ▸ g1)
theorem g24 : Good adj 5 (mems 3839) := by
  have datum : Data adj (mems 3839) (mems 77824) (mems 1) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3839).erase 2=mems 3835 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g23)
theorem g25 : Good adj 5 (mems 3515) := by
  have datum : Data adj (mems 3515) (mems 1179648) (mems 48) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3515).erase 7=mems 3387 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 datum (by decide +kernel) (eq.symm ▸ g19)
theorem g26 : Good adj 5 (mems 3579) := by
  have datum : Data adj (mems 3579) (mems 114688) (mems 3072) (mems 65536) (fun i : V => if i.val=16 then mems 182788 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3579).erase 6=mems 3515 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g25)
theorem g27 : Good adj 5 (mems 3583) := by
  have datum : Data adj (mems 3583) (mems 77824) (mems 257) (mems 65536) (fun i : V => if i.val=16 then mems 176641 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3583).erase 2=mems 3579 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g26)
theorem g28 : Good adj 5 (mems 951) := by
  have datum : Data adj (mems 951) (mems 36864) (mems 641) (mems 36864) (fun i : V => if i.val=12 then mems 59008 else if i.val=15 then mems 143937 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g29 : Good adj 5 (mems 2999) := by
  have datum : Data adj (mems 2999) (mems 1310720) (mems 36) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2999).erase 11=mems 951 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 datum (by decide +kernel) (eq.symm ▸ g28)
theorem g30 : Good adj 5 (mems 3063) := by
  have datum : Data adj (mems 3063) (mems 114688) (mems 2048) (mems 16384) (fun i : V => if i.val=14 then mems 628744 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3063).erase 6=mems 2999 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g29)
theorem g31 : Good adj 5 (mems 3071) := by
  have datum : Data adj (mems 3071) (mems 155648) (mems 514) (mems 131072) (fun i : V => if i.val=17 then mems 353282 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3071).erase 3=mems 3063 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g30)
theorem g32 : Good adj 5 (mems 943) := by
  have datum : Data adj (mems 943) (mems 40960) (mems 641) (mems 40960) (fun i : V => if i.val=13 then mems 55936 else if i.val=15 then mems 143937 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g33 : Good adj 5 (mems 1967) := by
  have datum : Data adj (mems 1967) (mems 655360) (mems 6) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1967).erase 10=mems 943 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 datum (by decide +kernel) (eq.symm ▸ g32)
theorem g34 : Good adj 5 (mems 2031) := by
  have datum : Data adj (mems 2031) (mems 114688) (mems 1024) (mems 16384) (fun i : V => if i.val=14 then mems 755728 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2031).erase 6=mems 1967 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g33)
theorem g35 : Good adj 5 (mems 2047) := by
  have datum : Data adj (mems 2047) (mems 282624) (mems 160) (mems 262144) (fun i : V => if i.val=18 then mems 219168 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2047).erase 4=mems 2031 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g34)
theorem s36 : Safe 5 (mems 4095) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4095) (mems 503808) (mems 1) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4095 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskOne graph live correct (by omega) (mems 2093056) (mems 503808) (mems 4095) stable (by decide +kernel) (by rw [eq]) (by decide +kernel)
    have num : 37+(mems 1).card+2*(mems 503808).card+1 ≤ 41+(mems 0).card+(masks adj (mems 503808) (mems 4095)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 4095).erase 0=mems 4094 := by decide +kernel
      change Safe 5 ((mems 4095).erase (0 : V))
      rw [eq]; exact (fromGood g3)
    · intro _; have eq : (mems 4095).erase 1=mems 4093 := by decide +kernel
      change Safe 5 ((mems 4095).erase (1 : V))
      rw [eq]; exact (fromGood g7)
    · intro _; have eq : (mems 4095).erase 2=mems 4091 := by decide +kernel
      change Safe 5 ((mems 4095).erase (2 : V))
      rw [eq]; exact (fromGood g11)
    · intro _; have eq : (mems 4095).erase 3=mems 4087 := by decide +kernel
      change Safe 5 ((mems 4095).erase (3 : V))
      rw [eq]; exact (fromGood g12)
    · intro _; have eq : (mems 4095).erase 4=mems 4079 := by decide +kernel
      change Safe 5 ((mems 4095).erase (4 : V))
      rw [eq]; exact (fromGood g16)
    · intro _; have eq : (mems 4095).erase 5=mems 4063 := by decide +kernel
      change Safe 5 ((mems 4095).erase (5 : V))
      rw [eq]; exact (fromGood g17)
    · intro _; have eq : (mems 4095).erase 6=mems 4031 := by decide +kernel
      change Safe 5 ((mems 4095).erase (6 : V))
      rw [eq]; exact (fromGood g18)
    · intro _; have eq : (mems 4095).erase 7=mems 3967 := by decide +kernel
      change Safe 5 ((mems 4095).erase (7 : V))
      rw [eq]; exact (fromGood g22)
    · intro _; have eq : (mems 4095).erase 8=mems 3839 := by decide +kernel
      change Safe 5 ((mems 4095).erase (8 : V))
      rw [eq]; exact (fromGood g24)
    · intro _; have eq : (mems 4095).erase 9=mems 3583 := by decide +kernel
      change Safe 5 ((mems 4095).erase (9 : V))
      rw [eq]; exact (fromGood g27)
    · intro _; have eq : (mems 4095).erase 10=mems 3071 := by decide +kernel
      change Safe 5 ((mems 4095).erase (10 : V))
      rw [eq]; exact (fromGood g31)
    · intro _; have eq : (mems 4095).erase 11=mems 2047 := by decide +kernel
      change Safe 5 ((mems 4095).erase (11 : V))
      rw [eq]; exact (fromGood g35)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g37 : Good adj 5 (mems 7137) := by
  have datum : Data adj (mems 7137) (mems 98304) (mems 6145) (mems 98304) (fun i : V => if i.val=15 then mems 204819 else if i.val=16 then mems 425989 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g38 : Good adj 5 (mems 7145) := by
  have datum : Data adj (mems 7145) (mems 24576) (mems 4992) (mems 24576) (fun i : V => if i.val=13 then mems 312452 else if i.val=14 then mems 565392 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 7145).erase 3=mems 7137 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g37)
theorem g39 : Good adj 5 (mems 10179) := by
  have datum : Data adj (mems 10179) (mems 98304) (mems 9217) (mems 98304) (fun i : V => if i.val=15 then mems 202785 else if i.val=16 then mems 425989 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g40 : Good adj 5 (mems 10195) := by
  have datum : Data adj (mems 10195) (mems 20480) (mems 9088) (mems 20480) (fun i : V => if i.val=12 then mems 182788 else if i.val=14 then mems 563336 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 10195).erase 4=mems 10179 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g39)
theorem g41 : Good adj 5 (mems 13249) := by
  have datum : Data adj (mems 13249) (mems 65536) (mems 12545) (mems 65536) (fun i : V => if i.val=16 then mems 409638 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g42 : Good adj 5 (mems 20386) := by
  have datum : Data adj (mems 20386) (mems 163840) (mems 18944) (mems 163840) (fun i : V => if i.val=15 then mems 143937 else if i.val=17 then mems 104457 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g43 : Good adj 5 (mems 20390) := by
  have datum : Data adj (mems 20390) (mems 12288) (mems 17280) (mems 12288) (fun i : V => if i.val=12 then mems 172561 else if i.val=13 then mems 299145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 20390).erase 2=mems 20386 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g42)
theorem g44 : Good adj 5 (mems 23456) := by
  have datum : Data adj (mems 23456) (mems 262144) (mems 20640) (mems 262144) (fun i : V => if i.val=18 then mems 107537 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g45 : Good adj 5 (mems 26498) := by
  have datum : Data adj (mems 26498) (mems 131072) (mems 25090) (mems 131072) (fun i : V => if i.val=17 then mems 104457 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g46 : Good adj 5 (mems 29568) := by
  have datum : Data adj (mems 29568) (mems 4) (mems 17280) (mems 4) (fun i : V => if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g47 : Good adj 5 (mems 36505) := by
  have datum : Data adj (mems 36505) (mems 147456) (mems 35328) (mems 147456) (fun i : V => if i.val=14 then mems 661568 else if i.val=17 then mems 88352 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g48 : Good adj 5 (mems 36509) := by
  have datum : Data adj (mems 36509) (mems 12288) (mems 33409) (mems 12288) (fun i : V => if i.val=12 then mems 156162 else if i.val=13 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 36509).erase 2=mems 36505 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g47)
theorem g49 : Good adj 5 (mems 39561) := by
  have datum : Data adj (mems 39561) (mems 1048576) (mems 37384) (mems 1048576) (fun i : V => if i.val=20 then mems 91394 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g50 : Good adj 5 (mems 42641) := by
  have datum : Data adj (mems 42641) (mems 524288) (mems 41104) (mems 524288) (fun i : V => if i.val=19 then mems 88352 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g51 : Good adj 5 (mems 45697) := by
  have datum : Data adj (mems 45697) (mems 2) (mems 8833) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g52 : Good adj 5 (mems 52868) := by
  have datum : Data adj (mems 52868) (mems 65536) (mems 52224) (mems 65536) (fun i : V => if i.val=16 then mems 397409 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g53 : Good adj 5 (mems 55936) := by
  have datum : Data adj (mems 55936) (mems 2) (mems 19072) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g54 : Good adj 5 (mems 59008) := by
  have datum : Data adj (mems 59008) (mems 8) (mems 34432) (mems 8) (fun i : V => if i.val=3 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g55 : Good adj 5 (mems 62080) := by
  have datum : Data adj (mems 62080) (mems 2) (mems 25216) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g56 : Good adj 5 (mems 68907) := by
  have datum : Data adj (mems 68907) (mems 40960) (mems 66561) (mems 40960) (fun i : V => if i.val=13 then mems 312452 else if i.val=15 then mems 143937 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g57 : Good adj 5 (mems 68923) := by
  have datum : Data adj (mems 68923) (mems 20480) (mems 67872) (mems 20480) (fun i : V => if i.val=12 then mems 182788 else if i.val=14 then mems 537024 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 68923).erase 4=mems 68907 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g56)
theorem g58 : Good adj 5 (mems 71977) := by
  have datum : Data adj (mems 71977) (mems 8192) (mems 69889) (mems 8192) (fun i : V => if i.val=13 then mems 312452 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g59 : Good adj 5 (mems 75027) := by
  have datum : Data adj (mems 75027) (mems 4096) (mems 73985) (mems 4096) (fun i : V => if i.val=12 then mems 182788 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g60 : Good adj 5 (mems 78081) := by
  have datum : Data adj (mems 78081) (mems 0) (mems 78081) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g61 : Good adj 5 (mems 85282) := by
  have datum : Data adj (mems 85282) (mems 32768) (mems 84992) (mems 32768) (fun i : V => if i.val=15 then mems 143937 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g62 : Good adj 5 (mems 88352) := by
  have datum : Data adj (mems 88352) (mems 4) (mems 18720) (mems 4) (fun i : V => if i.val=2 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g63 : Good adj 5 (mems 91394) := by
  have datum : Data adj (mems 91394) (mems 4) (mems 17666) (mems 4) (fun i : V => if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g64 : Good adj 5 (mems 101401) := by
  have datum : Data adj (mems 101401) (mems 16384) (mems 101376) (mems 16384) (fun i : V => if i.val=14 then mems 537024 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g65 : Good adj 5 (mems 104457) := by
  have datum : Data adj (mems 104457) (mems 2) (mems 67593) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g66 : Good adj 5 (mems 107537) := by
  have datum : Data adj (mems 107537) (mems 4) (mems 33809) (mems 4) (fun i : V => if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g67 : Good adj 5 (mems 117760) := by
  have datum : Data adj (mems 117760) (mems 0) (mems 117760) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g68 : Good adj 5 (mems 133747) := by
  have datum : Data adj (mems 133747) (mems 49152) (mems 133632) (mems 49152) (fun i : V => if i.val=14 then mems 563336 else if i.val=15 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g69 : Good adj 5 (mems 133751) := by
  have datum : Data adj (mems 133751) (mems 12288) (mems 131649) (mems 12288) (fun i : V => if i.val=12 then mems 59008 else if i.val=13 then mems 299145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 133751).erase 2=mems 133747 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g68)
theorem g70 : Good adj 5 (mems 137825) := by
  have datum : Data adj (mems 137825) (mems 524288) (mems 137280) (mems 524288) (fun i : V => if i.val=19 then mems 91394 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g71 : Good adj 5 (mems 139859) := by
  have datum : Data adj (mems 139859) (mems 16384) (mems 139778) (mems 16384) (fun i : V => if i.val=14 then mems 563336 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g72 : Good adj 5 (mems 143937) := by
  have datum : Data adj (mems 143937) (mems 4) (mems 131649) (mems 4) (fun i : V => if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g73 : Good adj 5 (mems 150054) := by
  have datum : Data adj (mems 150054) (mems 8192) (mems 147970) (mems 8192) (fun i : V => if i.val=13 then mems 299145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g74 : Good adj 5 (mems 154144) := by
  have datum : Data adj (mems 154144) (mems 8) (mems 6688) (mems 8) (fun i : V => if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g75 : Good adj 5 (mems 156162) := by
  have datum : Data adj (mems 156162) (mems 0) (mems 156162) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g76 : Good adj 5 (mems 166421) := by
  have datum : Data adj (mems 166421) (mems 262144) (mems 163845) (mems 262144) (fun i : V => if i.val=18 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g77 : Good adj 5 (mems 170497) := by
  have datum : Data adj (mems 170497) (mems 2) (mems 133633) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g78 : Good adj 5 (mems 172561) := by
  have datum : Data adj (mems 172561) (mems 8) (mems 33297) (mems 8) (fun i : V => if i.val=3 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g79 : Good adj 5 (mems 176641) := by
  have datum : Data adj (mems 176641) (mems 2) (mems 139777) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g80 : Good adj 5 (mems 182788) := by
  have datum : Data adj (mems 182788) (mems 8) (mems 35332) (mems 8) (fun i : V => if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g81 : Good adj 5 (mems 186880) := by
  have datum : Data adj (mems 186880) (mems 2) (mems 150016) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g82 : Good adj 5 (mems 198707) := by
  have datum : Data adj (mems 198707) (mems 1048576) (mems 196656) (mems 1048576) (fun i : V => if i.val=20 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g83 : Good adj 5 (mems 202785) := by
  have datum : Data adj (mems 202785) (mems 4) (mems 133153) (mems 4) (fun i : V => if i.val=2 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g84 : Good adj 5 (mems 204819) := by
  have datum : Data adj (mems 204819) (mems 4) (mems 131091) (mems 4) (fun i : V => if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g85 : Good adj 5 (mems 215074) := by
  have datum : Data adj (mems 215074) (mems 8) (mems 67618) (mems 8) (fun i : V => if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g86 : Good adj 5 (mems 219168) := by
  have datum : Data adj (mems 219168) (mems 4) (mems 149536) (mems 4) (fun i : V => if i.val=2 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g87 : Good adj 5 (mems 231441) := by
  have datum : Data adj (mems 231441) (mems 64) (mems 133137) (mems 64) (fun i : V => if i.val=6 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g88 : Good adj 5 (mems 235521) := by
  have datum : Data adj (mems 235521) (mems 2) (mems 198657) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g89 : Good adj 5 (mems 237585) := by
  have datum : Data adj (mems 237585) (mems 4) (mems 163857) (mems 4) (fun i : V => if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g90 : Good adj 5 (mems 263403) := by
  have datum : Data adj (mems 263403) (mems 49152) (mems 263296) (mems 49152) (fun i : V => if i.val=14 then mems 565392 else if i.val=15 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g91 : Good adj 5 (mems 263407) := by
  have datum : Data adj (mems 263407) (mems 12288) (mems 262337) (mems 12288) (fun i : V => if i.val=12 then mems 172561 else if i.val=13 then mems 55936 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 263407).erase 2=mems 263403 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g90)
theorem g92 : Good adj 5 (mems 266473) := by
  have datum : Data adj (mems 266473) (mems 16384) (mems 266400) (mems 16384) (fun i : V => if i.val=14 then mems 565392 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g93 : Good adj 5 (mems 271555) := by
  have datum : Data adj (mems 271555) (mems 1048576) (mems 271424) (mems 1048576) (fun i : V => if i.val=20 then mems 88352 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g94 : Good adj 5 (mems 274625) := by
  have datum : Data adj (mems 274625) (mems 4) (mems 262337) (mems 4) (fun i : V => if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g95 : Good adj 5 (mems 279718) := by
  have datum : Data adj (mems 279718) (mems 4096) (mems 278688) (mems 4096) (fun i : V => if i.val=12 then mems 172561 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g96 : Good adj 5 (mems 282784) := by
  have datum : Data adj (mems 282784) (mems 0) (mems 282784) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g97 : Good adj 5 (mems 287874) := by
  have datum : Data adj (mems 287874) (mems 8) (mems 263298) (mems 8) (fun i : V => if i.val=3 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g98 : Good adj 5 (mems 296077) := by
  have datum : Data adj (mems 296077) (mems 131072) (mems 294917) (mems 131072) (fun i : V => if i.val=17 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g99 : Good adj 5 (mems 299145) := by
  have datum : Data adj (mems 299145) (mems 2) (mems 262281) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g100 : Good adj 5 (mems 304257) := by
  have datum : Data adj (mems 304257) (mems 32) (mems 263297) (mems 32) (fun i : V => if i.val=5 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g101 : Good adj 5 (mems 307329) := by
  have datum : Data adj (mems 307329) (mems 2) (mems 270465) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g102 : Good adj 5 (mems 312452) := by
  have datum : Data adj (mems 312452) (mems 16) (mems 33924) (mems 16) (fun i : V => if i.val=4 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g103 : Good adj 5 (mems 320640) := by
  have datum : Data adj (mems 320640) (mems 8) (mems 296064) (mems 8) (fun i : V => if i.val=3 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g104 : Good adj 5 (mems 328747) := by
  have datum : Data adj (mems 328747) (mems 524288) (mems 327690) (mems 524288) (fun i : V => if i.val=19 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g105 : Good adj 5 (mems 331817) := by
  have datum : Data adj (mems 331817) (mems 4) (mems 262185) (mems 4) (fun i : V => if i.val=2 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g106 : Good adj 5 (mems 336899) := by
  have datum : Data adj (mems 336899) (mems 4) (mems 263171) (mems 4) (fun i : V => if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g107 : Good adj 5 (mems 345122) := by
  have datum : Data adj (mems 345122) (mems 16) (mems 66594) (mems 16) (fun i : V => if i.val=4 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g108 : Good adj 5 (mems 353282) := by
  have datum : Data adj (mems 353282) (mems 4) (mems 279554) (mems 4) (fun i : V => if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g109 : Good adj 5 (mems 361481) := by
  have datum : Data adj (mems 361481) (mems 64) (mems 263177) (mems 64) (fun i : V => if i.val=6 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g110 : Good adj 5 (mems 364553) := by
  have datum : Data adj (mems 364553) (mems 2) (mems 327689) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g111 : Good adj 5 (mems 369665) := by
  have datum : Data adj (mems 369665) (mems 4) (mems 295937) (mems 4) (fun i : V => if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g112 : Good adj 5 (mems 393319) := by
  have datum : Data adj (mems 393319) (mems 32768) (mems 393221) (mems 32768) (fun i : V => if i.val=15 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g113 : Good adj 5 (mems 397409) := by
  have datum : Data adj (mems 397409) (mems 16) (mems 131169) (mems 16) (fun i : V => if i.val=4 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g114 : Good adj 5 (mems 401475) := by
  have datum : Data adj (mems 401475) (mems 8) (mems 262211) (mems 8) (fun i : V => if i.val=3 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g115 : Good adj 5 (mems 405569) := by
  have datum : Data adj (mems 405569) (mems 4) (mems 393281) (mems 4) (fun i : V => if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g116 : Good adj 5 (mems 409638) := by
  have datum : Data adj (mems 409638) (mems 8) (mems 262182) (mems 8) (fun i : V => if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g117 : Good adj 5 (mems 425989) := by
  have datum : Data adj (mems 425989) (mems 0) (mems 425989) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g118 : Good adj 5 (mems 458787) := by
  have datum : Data adj (mems 458787) (mems 128) (mems 262179) (mems 128) (fun i : V => if i.val=7 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g119 : Good adj 5 (mems 462881) := by
  have datum : Data adj (mems 462881) (mems 4) (mems 393249) (mems 4) (fun i : V => if i.val=2 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g120 : Good adj 5 (mems 466947) := by
  have datum : Data adj (mems 466947) (mems 4) (mems 393219) (mems 4) (fun i : V => if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g121 : Good adj 5 (mems 475170) := by
  have datum : Data adj (mems 475170) (mems 8) (mems 327714) (mems 8) (fun i : V => if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g122 : Good adj 5 (mems 503809) := by
  have datum : Data adj (mems 503809) (mems 260) (mems 1) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g123 : Good adj 5 (mems 526810) := by
  have datum : Data adj (mems 526810) (mems 49152) (mems 526464) (mems 49152) (fun i : V => if i.val=14 then mems 45697 else if i.val=15 then mems 154144 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g124 : Good adj 5 (mems 526814) := by
  have datum : Data adj (mems 526814) (mems 12288) (mems 524736) (mems 12288) (fun i : V => if i.val=12 then mems 59008 else if i.val=13 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 526814).erase 2=mems 526810 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g123)
theorem g125 : Good adj 5 (mems 530888) := by
  have datum : Data adj (mems 530888) (mems 131072) (mems 530496) (mems 131072) (fun i : V => if i.val=17 then mems 107537 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g126 : Good adj 5 (mems 532946) := by
  have datum : Data adj (mems 532946) (mems 32768) (mems 532624) (mems 32768) (fun i : V => if i.val=15 then mems 154144 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g127 : Good adj 5 (mems 537024) := by
  have datum : Data adj (mems 537024) (mems 4) (mems 524736) (mems 4) (fun i : V => if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g128 : Good adj 5 (mems 543110) := by
  have datum : Data adj (mems 543110) (mems 1048576) (mems 540932) (mems 1048576) (fun i : V => if i.val=20 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g129 : Good adj 5 (mems 547200) := by
  have datum : Data adj (mems 547200) (mems 1) (mems 6528) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g130 : Good adj 5 (mems 549250) := by
  have datum : Data adj (mems 549250) (mems 1) (mems 8578) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g131 : Good adj 5 (mems 553344) := by
  have datum : Data adj (mems 553344) (mems 1) (mems 12672) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g132 : Good adj 5 (mems 559260) := by
  have datum : Data adj (mems 559260) (mems 8192) (mems 557200) (mems 8192) (fun i : V => if i.val=13 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g133 : Good adj 5 (mems 563336) := by
  have datum : Data adj (mems 563336) (mems 2) (mems 526472) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g134 : Good adj 5 (mems 565392) := by
  have datum : Data adj (mems 565392) (mems 0) (mems 565392) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g135 : Good adj 5 (mems 575620) := by
  have datum : Data adj (mems 575620) (mems 1) (mems 34948) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g136 : Good adj 5 (mems 579712) := by
  have datum : Data adj (mems 579712) (mems 1) (mems 39040) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g137 : Good adj 5 (mems 592154) := by
  have datum : Data adj (mems 592154) (mems 262144) (mems 589834) (mems 262144) (fun i : V => if i.val=18 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g138 : Good adj 5 (mems 596232) := by
  have datum : Data adj (mems 596232) (mems 4) (mems 526600) (mems 4) (fun i : V => if i.val=2 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g139 : Good adj 5 (mems 598290) := by
  have datum : Data adj (mems 598290) (mems 4) (mems 524562) (mems 4) (fun i : V => if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g140 : Good adj 5 (mems 608514) := by
  have datum : Data adj (mems 608514) (mems 1) (mems 67842) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g141 : Good adj 5 (mems 612608) := by
  have datum : Data adj (mems 612608) (mems 1) (mems 71936) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g142 : Good adj 5 (mems 614658) := by
  have datum : Data adj (mems 614658) (mems 1) (mems 73986) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g143 : Good adj 5 (mems 624664) := by
  have datum : Data adj (mems 624664) (mems 32) (mems 67608) (mems 32) (fun i : V => if i.val=5 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g144 : Good adj 5 (mems 628744) := by
  have datum : Data adj (mems 628744) (mems 2) (mems 591880) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g145 : Good adj 5 (mems 657494) := by
  have datum : Data adj (mems 657494) (mems 4096) (mems 657472) (mems 4096) (fun i : V => if i.val=12 then mems 59008 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g146 : Good adj 5 (mems 661568) := by
  have datum : Data adj (mems 661568) (mems 0) (mems 661568) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g147 : Good adj 5 (mems 663634) := by
  have datum : Data adj (mems 663634) (mems 8) (mems 524370) (mems 8) (fun i : V => if i.val=3 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g148 : Good adj 5 (mems 673798) := by
  have datum : Data adj (mems 673798) (mems 1) (mems 133126) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g149 : Good adj 5 (mems 690196) := by
  have datum : Data adj (mems 690196) (mems 32) (mems 133140) (mems 32) (fun i : V => if i.val=5 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g150 : Good adj 5 (mems 706564) := by
  have datum : Data adj (mems 706564) (mems 1) (mems 165892) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g151 : Good adj 5 (mems 722962) := by
  have datum : Data adj (mems 722962) (mems 128) (mems 526354) (mems 128) (fun i : V => if i.val=7 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g152 : Good adj 5 (mems 729106) := by
  have datum : Data adj (mems 729106) (mems 4) (mems 655378) (mems 4) (fun i : V => if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g153 : Good adj 5 (mems 739330) := by
  have datum : Data adj (mems 739330) (mems 1) (mems 198658) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g154 : Good adj 5 (mems 755728) := by
  have datum : Data adj (mems 755728) (mems 32) (mems 198672) (mems 32) (fun i : V => if i.val=5 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g155 : Good adj 5 (mems 776192) := by
  have datum : Data adj (mems 776192) (mems 1088) (mems 2048) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g156 : Good adj 5 (mems 786638) := by
  have datum : Data adj (mems 786638) (mems 65536) (mems 786442) (mems 65536) (fun i : V => if i.val=16 then mems 154144 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g157 : Good adj 5 (mems 790728) := by
  have datum : Data adj (mems 790728) (mems 16) (mems 524488) (mems 16) (fun i : V => if i.val=4 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g158 : Good adj 5 (mems 794818) := by
  have datum : Data adj (mems 794818) (mems 32) (mems 262338) (mems 32) (fun i : V => if i.val=5 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g159 : Good adj 5 (mems 798912) := by
  have datum : Data adj (mems 798912) (mems 4) (mems 786624) (mems 4) (fun i : V => if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g160 : Good adj 5 (mems 802950) := by
  have datum : Data adj (mems 802950) (mems 1) (mems 262278) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g161 : Good adj 5 (mems 811138) := by
  have datum : Data adj (mems 811138) (mems 1) (mems 270466) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g162 : Good adj 5 (mems 819340) := by
  have datum : Data adj (mems 819340) (mems 32) (mems 262284) (mems 32) (fun i : V => if i.val=5 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g163 : Good adj 5 (mems 823432) := by
  have datum : Data adj (mems 823432) (mems 2) (mems 786568) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g164 : Good adj 5 (mems 835716) := by
  have datum : Data adj (mems 835716) (mems 1) (mems 295044) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g165 : Good adj 5 (mems 848000) := by
  have datum : Data adj (mems 848000) (mems 48) (mems 128) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g166 : Good adj 5 (mems 851978) := by
  have datum : Data adj (mems 851978) (mems 0) (mems 851978) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g167 : Good adj 5 (mems 917574) := by
  have datum : Data adj (mems 917574) (mems 256) (mems 524358) (mems 256) (fun i : V => if i.val=8 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g168 : Good adj 5 (mems 925762) := by
  have datum : Data adj (mems 925762) (mems 8) (mems 786498) (mems 8) (fun i : V => if i.val=3 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g169 : Good adj 5 (mems 933894) := by
  have datum : Data adj (mems 933894) (mems 1) (mems 393222) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g170 : Good adj 5 (mems 1007618) := by
  have datum : Data adj (mems 1007618) (mems 520) (mems 2) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g171 : Good adj 5 (mems 1050488) := by
  have datum : Data adj (mems 1050488) (mems 49152) (mems 1050112) (mems 49152) (fun i : V => if i.val=14 then mems 45697 else if i.val=15 then mems 156162 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g172 : Good adj 5 (mems 1050492) := by
  have datum : Data adj (mems 1050492) (mems 12288) (mems 1049408) (mems 12288) (fun i : V => if i.val=12 then mems 156162 else if i.val=13 then mems 55936 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1050492).erase 2=mems 1050488 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g171)
theorem g173 : Good adj 5 (mems 1053544) := by
  have datum : Data adj (mems 1053544) (mems 32768) (mems 1053192) (mems 32768) (fun i : V => if i.val=15 then mems 156162 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g174 : Good adj 5 (mems 1058640) := by
  have datum : Data adj (mems 1058640) (mems 262144) (mems 1057856) (mems 262144) (fun i : V => if i.val=18 then mems 104457 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g175 : Good adj 5 (mems 1061696) := by
  have datum : Data adj (mems 1061696) (mems 2) (mems 9024) (mems 2) (fun i : V => if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g176 : Good adj 5 (mems 1066788) := by
  have datum : Data adj (mems 1066788) (mems 524288) (mems 1065220) (mems 524288) (fun i : V => if i.val=19 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g177 : Good adj 5 (mems 1069856) := by
  have datum : Data adj (mems 1069856) (mems 1) (mems 4896) (mems 1) (fun i : V => if i.val=0 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g178 : Good adj 5 (mems 1074944) := by
  have datum : Data adj (mems 1074944) (mems 1) (mems 9984) (mems 1) (fun i : V => if i.val=0 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g179 : Good adj 5 (mems 1078016) := by
  have datum : Data adj (mems 1078016) (mems 1) (mems 13056) (mems 1) (fun i : V => if i.val=0 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g180 : Good adj 5 (mems 1082908) := by
  have datum : Data adj (mems 1082908) (mems 4096) (mems 1081864) (mems 4096) (fun i : V => if i.val=12 then mems 156162 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g181 : Good adj 5 (mems 1085960) := by
  have datum : Data adj (mems 1085960) (mems 0) (mems 1085960) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g182 : Good adj 5 (mems 1091088) := by
  have datum : Data adj (mems 1091088) (mems 2) (mems 9744) (mems 2) (fun i : V => if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g183 : Good adj 5 (mems 1099268) := by
  have datum : Data adj (mems 1099268) (mems 1) (mems 34308) (mems 1) (fun i : V => if i.val=0 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g184 : Good adj 5 (mems 1107456) := by
  have datum : Data adj (mems 1107456) (mems 1) (mems 42496) (mems 1) (fun i : V => if i.val=0 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g185 : Good adj 5 (mems 1115448) := by
  have datum : Data adj (mems 1115448) (mems 131072) (mems 1114160) (mems 131072) (fun i : V => if i.val=17 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g186 : Good adj 5 (mems 1118504) := by
  have datum : Data adj (mems 1118504) (mems 2) (mems 65832) (mems 2) (fun i : V => if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g187 : Good adj 5 (mems 1123600) := by
  have datum : Data adj (mems 1123600) (mems 4) (mems 1049872) (mems 4) (fun i : V => if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g188 : Good adj 5 (mems 1131808) := by
  have datum : Data adj (mems 1131808) (mems 1) (mems 66848) (mems 1) (fun i : V => if i.val=0 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g189 : Good adj 5 (mems 1134880) := by
  have datum : Data adj (mems 1134880) (mems 1) (mems 69920) (mems 1) (fun i : V => if i.val=0 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g190 : Good adj 5 (mems 1139968) := by
  have datum : Data adj (mems 1139968) (mems 1) (mems 75008) (mems 1) (fun i : V => if i.val=0 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g191 : Good adj 5 (mems 1147928) := by
  have datum : Data adj (mems 1147928) (mems 2) (mems 66584) (mems 2) (fun i : V => if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g192 : Good adj 5 (mems 1156112) := by
  have datum : Data adj (mems 1156112) (mems 2) (mems 74768) (mems 2) (fun i : V => if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g193 : Good adj 5 (mems 1180276) := by
  have datum : Data adj (mems 1180276) (mems 65536) (mems 1179696) (mems 65536) (fun i : V => if i.val=16 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g194 : Good adj 5 (mems 1184352) := by
  have datum : Data adj (mems 1184352) (mems 2) (mems 131680) (mems 2) (fun i : V => if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g195 : Good adj 5 (mems 1188432) := by
  have datum : Data adj (mems 1188432) (mems 8) (mems 1049168) (mems 8) (fun i : V => if i.val=3 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g196 : Good adj 5 (mems 1192512) := by
  have datum : Data adj (mems 1192512) (mems 2) (mems 139840) (mems 2) (fun i : V => if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g197 : Good adj 5 (mems 1196580) := by
  have datum : Data adj (mems 1196580) (mems 1) (mems 131620) (mems 1) (fun i : V => if i.val=0 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g198 : Good adj 5 (mems 1200672) := by
  have datum : Data adj (mems 1200672) (mems 1) (mems 135712) (mems 1) (fun i : V => if i.val=0 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g199 : Good adj 5 (mems 1212948) := by
  have datum : Data adj (mems 1212948) (mems 2) (mems 131604) (mems 2) (fun i : V => if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g200 : Good adj 5 (mems 1221136) := by
  have datum : Data adj (mems 1221136) (mems 2) (mems 139792) (mems 2) (fun i : V => if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g201 : Good adj 5 (mems 1229316) := by
  have datum : Data adj (mems 1229316) (mems 1) (mems 164356) (mems 1) (fun i : V => if i.val=0 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g202 : Good adj 5 (mems 1241600) := by
  have datum : Data adj (mems 1241600) (mems 10) (mems 512) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g203 : Good adj 5 (mems 1245232) := by
  have datum : Data adj (mems 1245232) (mems 0) (mems 1245232) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g204 : Good adj 5 (mems 1311852) := by
  have datum : Data adj (mems 1311852) (mems 8192) (mems 1311808) (mems 8192) (fun i : V => if i.val=13 then mems 55936 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g205 : Good adj 5 (mems 1314920) := by
  have datum : Data adj (mems 1314920) (mems 2) (mems 262248) (mems 2) (fun i : V => if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g206 : Good adj 5 (mems 1320000) := by
  have datum : Data adj (mems 1320000) (mems 0) (mems 1320000) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g207 : Good adj 5 (mems 1328164) := by
  have datum : Data adj (mems 1328164) (mems 1) (mems 263204) (mems 1) (fun i : V => if i.val=0 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g208 : Good adj 5 (mems 1344524) := by
  have datum : Data adj (mems 1344524) (mems 2) (mems 263180) (mems 2) (fun i : V => if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g209 : Good adj 5 (mems 1360900) := by
  have datum : Data adj (mems 1360900) (mems 1) (mems 295940) (mems 1) (fun i : V => if i.val=0 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g210 : Good adj 5 (mems 1377320) := by
  have datum : Data adj (mems 1377320) (mems 128) (mems 263208) (mems 128) (fun i : V => if i.val=7 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g211 : Good adj 5 (mems 1380392) := by
  have datum : Data adj (mems 1380392) (mems 2) (mems 327720) (mems 2) (fun i : V => if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g212 : Good adj 5 (mems 1393696) := by
  have datum : Data adj (mems 1393696) (mems 1) (mems 328736) (mems 1) (fun i : V => if i.val=0 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g213 : Good adj 5 (mems 1410056) := by
  have datum : Data adj (mems 1410056) (mems 2) (mems 328712) (mems 2) (fun i : V => if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g214 : Good adj 5 (mems 1434624) := by
  have datum : Data adj (mems 1434624) (mems 2112) (mems 1024) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g215 : Good adj 5 (mems 1441892) := by
  have datum : Data adj (mems 1441892) (mems 128) (mems 262244) (mems 128) (fun i : V => if i.val=7 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g216 : Good adj 5 (mems 1445984) := by
  have datum : Data adj (mems 1445984) (mems 2) (mems 393312) (mems 2) (fun i : V => if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g217 : Good adj 5 (mems 1458212) := by
  have datum : Data adj (mems 1458212) (mems 1) (mems 393252) (mems 1) (fun i : V => if i.val=0 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g218 : Good adj 5 (mems 1527840) := by
  have datum : Data adj (mems 1527840) (mems 144) (mems 32) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g219 : Good adj 5 (mems 1573212) := by
  have datum : Data adj (mems 1573212) (mems 16384) (mems 1573124) (mems 16384) (fun i : V => if i.val=14 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g220 : Good adj 5 (mems 1577288) := by
  have datum : Data adj (mems 1577288) (mems 1) (mems 4424) (mems 1) (fun i : V => if i.val=0 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g221 : Good adj 5 (mems 1581392) := by
  have datum : Data adj (mems 1581392) (mems 1) (mems 8528) (mems 1) (fun i : V => if i.val=0 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g222 : Good adj 5 (mems 1585472) := by
  have datum : Data adj (mems 1585472) (mems 1) (mems 12608) (mems 1) (fun i : V => if i.val=0 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g223 : Good adj 5 (mems 1589508) := by
  have datum : Data adj (mems 1589508) (mems 0) (mems 1589508) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g224 : Good adj 5 (mems 1605660) := by
  have datum : Data adj (mems 1605660) (mems 1) (mems 32796) (mems 1) (fun i : V => if i.val=0 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g225 : Good adj 5 (mems 1638680) := by
  have datum : Data adj (mems 1638680) (mems 1) (mems 65816) (mems 1) (fun i : V => if i.val=0 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g226 : Good adj 5 (mems 1642760) := by
  have datum : Data adj (mems 1642760) (mems 1) (mems 69896) (mems 1) (fun i : V => if i.val=0 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g227 : Good adj 5 (mems 1646864) := by
  have datum : Data adj (mems 1646864) (mems 1) (mems 74000) (mems 1) (fun i : V => if i.val=0 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g228 : Good adj 5 (mems 1667328) := by
  have datum : Data adj (mems 1667328) (mems 5) (mems 256) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g229 : Good adj 5 (mems 1671192) := by
  have datum : Data adj (mems 1671192) (mems 1) (mems 98328) (mems 1) (fun i : V => if i.val=0 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g230 : Good adj 5 (mems 1704020) := by
  have datum : Data adj (mems 1704020) (mems 1) (mems 131156) (mems 1) (fun i : V => if i.val=0 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g231 : Good adj 5 (mems 1712208) := by
  have datum : Data adj (mems 1712208) (mems 1) (mems 139344) (mems 1) (fun i : V => if i.val=0 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g232 : Good adj 5 (mems 1736724) := by
  have datum : Data adj (mems 1736724) (mems 1) (mems 163860) (mems 1) (fun i : V => if i.val=0 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g233 : Good adj 5 (mems 1810448) := by
  have datum : Data adj (mems 1810448) (mems 160) (mems 16) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g234 : Good adj 5 (mems 1835084) := by
  have datum : Data adj (mems 1835084) (mems 1) (mems 262220) (mems 1) (fun i : V => if i.val=0 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g235 : Good adj 5 (mems 1839176) := by
  have datum : Data adj (mems 1839176) (mems 1) (mems 266312) (mems 1) (fun i : V => if i.val=0 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g236 : Good adj 5 (mems 1867788) := by
  have datum : Data adj (mems 1867788) (mems 1) (mems 294924) (mems 1) (fun i : V => if i.val=0 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g237 : Good adj 5 (mems 1937416) := by
  have datum : Data adj (mems 1937416) (mems 514) (mems 8) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g238 : Good adj 5 (mems 1966148) := by
  have datum : Data adj (mems 1966148) (mems 1) (mems 393284) (mems 1) (fun i : V => if i.val=0 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g239 : Good adj 5 (mems 1978432) := by
  have datum : Data adj (mems 1978432) (mems 3072) (mems 64) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g240 : Good adj 5 (mems 2015236) := by
  have datum : Data adj (mems 2015236) (mems 257) (mems 4) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g241 : Good adj 5 (mems 1019904) := by
  have datum : Data adj (mems 1019904) (mems 256) (mems 593920) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g242 : Good adj 5 (mems 1036288) := by
  have datum : Data adj (mems 1036288) (mems 80) (mems 655360) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1036288).erase 14=mems 1019904 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g241)
theorem g243 : Good adj 5 (mems 1044480) := by
  have datum : Data adj (mems 1044480) (mems 44) (mems 262144) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1044480).erase 13=mems 1036288 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g242)
theorem g244 : Good adj 5 (mems 2093056) := by
  have datum : Data adj (mems 2093056) (mems 2179) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2093056).erase 20=mems 1044480 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g243)
theorem rootsSafe (i : Fin 197) : Safe 5 (zone i) := by
  fin_cases i
  · exact s36
  · exact (fromGood g38)
  · exact (fromGood g40)
  · exact (fromGood g41)
  · exact (fromGood g43)
  · exact (fromGood g44)
  · exact (fromGood g45)
  · exact (fromGood g46)
  · exact (fromGood g48)
  · exact (fromGood g49)
  · exact (fromGood g50)
  · exact (fromGood g51)
  · exact (fromGood g52)
  · exact (fromGood g53)
  · exact (fromGood g54)
  · exact (fromGood g55)
  · exact (fromGood g57)
  · exact (fromGood g58)
  · exact (fromGood g59)
  · exact (fromGood g60)
  · exact (fromGood g61)
  · exact (fromGood g62)
  · exact (fromGood g63)
  · exact (fromGood g64)
  · exact (fromGood g65)
  · exact (fromGood g66)
  · exact (fromGood g67)
  · exact (fromGood g69)
  · exact (fromGood g70)
  · exact (fromGood g71)
  · exact (fromGood g72)
  · exact (fromGood g73)
  · exact (fromGood g74)
  · exact (fromGood g75)
  · exact (fromGood g76)
  · exact (fromGood g77)
  · exact (fromGood g78)
  · exact (fromGood g79)
  · exact (fromGood g80)
  · exact (fromGood g81)
  · exact (fromGood g82)
  · exact (fromGood g83)
  · exact (fromGood g84)
  · exact (fromGood g85)
  · exact (fromGood g86)
  · exact (fromGood g87)
  · exact (fromGood g88)
  · exact (fromGood g89)
  · exact (fromGood g91)
  · exact (fromGood g92)
  · exact (fromGood g93)
  · exact (fromGood g94)
  · exact (fromGood g95)
  · exact (fromGood g96)
  · exact (fromGood g97)
  · exact (fromGood g98)
  · exact (fromGood g99)
  · exact (fromGood g100)
  · exact (fromGood g101)
  · exact (fromGood g102)
  · exact (fromGood g103)
  · exact (fromGood g104)
  · exact (fromGood g105)
  · exact (fromGood g106)
  · exact (fromGood g107)
  · exact (fromGood g108)
  · exact (fromGood g109)
  · exact (fromGood g110)
  · exact (fromGood g111)
  · exact (fromGood g112)
  · exact (fromGood g113)
  · exact (fromGood g114)
  · exact (fromGood g115)
  · exact (fromGood g116)
  · exact (fromGood g117)
  · exact (fromGood g118)
  · exact (fromGood g119)
  · exact (fromGood g120)
  · exact (fromGood g121)
  · exact (fromGood g122)
  · exact (fromGood g124)
  · exact (fromGood g125)
  · exact (fromGood g126)
  · exact (fromGood g127)
  · exact (fromGood g128)
  · exact (fromGood g129)
  · exact (fromGood g130)
  · exact (fromGood g131)
  · exact (fromGood g132)
  · exact (fromGood g133)
  · exact (fromGood g134)
  · exact (fromGood g135)
  · exact (fromGood g136)
  · exact (fromGood g137)
  · exact (fromGood g138)
  · exact (fromGood g139)
  · exact (fromGood g140)
  · exact (fromGood g141)
  · exact (fromGood g142)
  · exact (fromGood g143)
  · exact (fromGood g144)
  · exact (fromGood g145)
  · exact (fromGood g146)
  · exact (fromGood g147)
  · exact (fromGood g148)
  · exact (fromGood g149)
  · exact (fromGood g150)
  · exact (fromGood g151)
  · exact (fromGood g152)
  · exact (fromGood g153)
  · exact (fromGood g154)
  · exact (fromGood g155)
  · exact (fromGood g156)
  · exact (fromGood g157)
  · exact (fromGood g158)
  · exact (fromGood g159)
  · exact (fromGood g160)
  · exact (fromGood g161)
  · exact (fromGood g162)
  · exact (fromGood g163)
  · exact (fromGood g164)
  · exact (fromGood g165)
  · exact (fromGood g166)
  · exact (fromGood g167)
  · exact (fromGood g168)
  · exact (fromGood g169)
  · exact (fromGood g170)
  · exact (fromGood g172)
  · exact (fromGood g173)
  · exact (fromGood g174)
  · exact (fromGood g175)
  · exact (fromGood g176)
  · exact (fromGood g177)
  · exact (fromGood g178)
  · exact (fromGood g179)
  · exact (fromGood g180)
  · exact (fromGood g181)
  · exact (fromGood g182)
  · exact (fromGood g183)
  · exact (fromGood g184)
  · exact (fromGood g185)
  · exact (fromGood g186)
  · exact (fromGood g187)
  · exact (fromGood g188)
  · exact (fromGood g189)
  · exact (fromGood g190)
  · exact (fromGood g191)
  · exact (fromGood g192)
  · exact (fromGood g193)
  · exact (fromGood g194)
  · exact (fromGood g195)
  · exact (fromGood g196)
  · exact (fromGood g197)
  · exact (fromGood g198)
  · exact (fromGood g199)
  · exact (fromGood g200)
  · exact (fromGood g201)
  · exact (fromGood g202)
  · exact (fromGood g203)
  · exact (fromGood g204)
  · exact (fromGood g205)
  · exact (fromGood g206)
  · exact (fromGood g207)
  · exact (fromGood g208)
  · exact (fromGood g209)
  · exact (fromGood g210)
  · exact (fromGood g211)
  · exact (fromGood g212)
  · exact (fromGood g213)
  · exact (fromGood g214)
  · exact (fromGood g215)
  · exact (fromGood g216)
  · exact (fromGood g217)
  · exact (fromGood g218)
  · exact (fromGood g219)
  · exact (fromGood g220)
  · exact (fromGood g221)
  · exact (fromGood g222)
  · exact (fromGood g223)
  · exact (fromGood g224)
  · exact (fromGood g225)
  · exact (fromGood g226)
  · exact (fromGood g227)
  · exact (fromGood g228)
  · exact (fromGood g229)
  · exact (fromGood g230)
  · exact (fromGood g231)
  · exact (fromGood g232)
  · exact (fromGood g233)
  · exact (fromGood g234)
  · exact (fromGood g235)
  · exact (fromGood g236)
  · exact (fromGood g237)
  · exact (fromGood g238)
  · exact (fromGood g239)
  · exact (fromGood g240)
  · exact (fromGood g244)
end Level5
namespace Level4
theorem g0 : Good adj 4 (mems 3824) := by
  have datum : Data adj (mems 3824) (mems 327680) (mems 1056) (mems 327680) (fun i : V => if i.val=16 then mems 409638 else if i.val=18 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g1 : Good adj 4 (mems 3832) := by
  have datum : Data adj (mems 3832) (mems 24576) (mems 1664) (mems 24576) (fun i : V => if i.val=13 then mems 312452 else if i.val=14 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3832).erase 3=mems 3824 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g0)
theorem g2 : Good adj 4 (mems 4088) := by
  have datum : Data adj (mems 4088) (mems 425984) (mems 0) (mems 32768) (fun i : V => if i.val=15 then mems 466947 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4088).erase 8=mems 3832 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g1)
theorem g3 : Good adj 4 (mems 4092) := by
  have datum : Data adj (mems 4092) (mems 77824) (mems 256) (mems 4096) (fun i : V => if i.val=12 then mems 466947 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4092).erase 2=mems 4088 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g2)
theorem g4 : Good adj 4 (mems 3786) := by
  have datum : Data adj (mems 3786) (mems 196608) (mems 2050) (mems 196608) (fun i : V => if i.val=16 then mems 409638 else if i.val=17 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g5 : Good adj 4 (mems 3818) := by
  have datum : Data adj (mems 3818) (mems 40960) (mems 1664) (mems 40960) (fun i : V => if i.val=13 then mems 312452 else if i.val=15 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3818).erase 5=mems 3786 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g4)
theorem g6 : Good adj 4 (mems 3834) := by
  have datum : Data adj (mems 3834) (mems 282624) (mems 160) (mems 282624) (fun i : V => if i.val=12 then mems 835716 else if i.val=14 then mems 307329 else if i.val=18 then mems 553344 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3834).erase 4=mems 3818 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g5)
theorem g7 : Good adj 4 (mems 4090) := by
  have datum : Data adj (mems 4090) (mems 425984) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4090).erase 8=mems 3834 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g6)
theorem g8 : Good adj 4 (mems 3568) := by
  have datum : Data adj (mems 3568) (mems 163840) (mems 2064) (mems 163840) (fun i : V => if i.val=15 then mems 156162 else if i.val=17 then mems 104457 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g9 : Good adj 4 (mems 3572) := by
  have datum : Data adj (mems 3572) (mems 12288) (mems 448) (mems 12288) (fun i : V => if i.val=12 then mems 156162 else if i.val=13 then mems 299145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3572).erase 2=mems 3568 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g8)
theorem g10 : Good adj 4 (mems 4084) := by
  have datum : Data adj (mems 4084) (mems 851968) (mems 0) (mems 524288) (fun i : V => if i.val=19 then mems 364553 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4084).erase 9=mems 3572 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 datum (by decide +kernel) (eq.symm ▸ g9)
theorem g11 : Good adj 4 (mems 4086) := by
  have datum : Data adj (mems 4086) (mems 1085440) (mems 512) (mems 1048576) (fun i : V => if i.val=20 then mems 176641 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4086).erase 1=mems 4084 := by decide +kernel
  exact .pivot _ _ _ _ _ 1 datum (by decide +kernel) (eq.symm ▸ g10)
theorem g12 : Good adj 4 (mems 3914) := by
  have datum : Data adj (mems 3914) (mems 163840) (mems 2560) (mems 163840) (fun i : V => if i.val=15 then mems 154144 else if i.val=17 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g13 : Good adj 4 (mems 3918) := by
  have datum : Data adj (mems 3918) (mems 12288) (mems 832) (mems 12288) (fun i : V => if i.val=12 then mems 172561 else if i.val=13 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3918).erase 2=mems 3914 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g12)
theorem g14 : Good adj 4 (mems 4046) := by
  have datum : Data adj (mems 4046) (mems 1245184) (mems 0) (mems 1048576) (fun i : V => if i.val=20 then mems 237585 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4046).erase 7=mems 3918 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 datum (by decide +kernel) (eq.symm ▸ g13)
theorem g15 : Good adj 4 (mems 4078) := by
  have datum : Data adj (mems 4078) (mems 565248) (mems 128) (mems 524288) (fun i : V => if i.val=19 then mems 237585 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4078).erase 5=mems 4046 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g14)
theorem g16 : Good adj 4 (mems 3802) := by
  have datum : Data adj (mems 3802) (mems 20480) (mems 2688) (mems 20480) (fun i : V => if i.val=12 then mems 182788 else if i.val=14 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3802).erase 4=mems 3786 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g4)
theorem g17 : Good adj 4 (mems 4058) := by
  have datum : Data adj (mems 4058) (mems 425984) (mems 0) (mems 32768) (fun i : V => if i.val=15 then mems 462881 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4058).erase 8=mems 3802 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g16)
theorem g18 : Good adj 4 (mems 4062) := by
  have datum : Data adj (mems 4062) (mems 77824) (mems 256) (mems 8192) (fun i : V => if i.val=13 then mems 462881 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4062).erase 2=mems 4058 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g17)
theorem g19 : Good adj 4 (mems 2746) := by
  have datum : Data adj (mems 2746) (mems 270336) (mems 130) (mems 270336) (fun i : V => if i.val=13 then mems 312452 else if i.val=18 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g20 : Good adj 4 (mems 3770) := by
  have datum : Data adj (mems 3770) (mems 135168) (mems 2592) (mems 135168) (fun i : V => if i.val=12 then mems 182788 else if i.val=17 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3770).erase 10=mems 2746 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 datum (by decide +kernel) (eq.symm ▸ g19)
theorem g21 : Good adj 4 (mems 4026) := by
  have datum : Data adj (mems 4026) (mems 425984) (mems 0) (mems 32768) (fun i : V => if i.val=15 then mems 405569 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4026).erase 8=mems 3770 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g20)
theorem g22 : Good adj 4 (mems 4030) := by
  have datum : Data adj (mems 4030) (mems 77824) (mems 256) (mems 65536) (fun i : V => if i.val=16 then mems 405569 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4030).erase 2=mems 4026 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g21)
theorem g23 : Good adj 4 (mems 3690) := by
  have datum : Data adj (mems 3690) (mems 40960) (mems 1536) (mems 40960) (fun i : V => if i.val=13 then mems 312452 else if i.val=15 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g24 : Good adj 4 (mems 3706) := by
  have datum : Data adj (mems 3706) (mems 20480) (mems 2592) (mems 20480) (fun i : V => if i.val=12 then mems 182788 else if i.val=14 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3706).erase 4=mems 3690 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g23)
theorem g25 : Good adj 4 (mems 3962) := by
  have datum : Data adj (mems 3962) (mems 425984) (mems 0) (mems 131072) (fun i : V => if i.val=17 then mems 307329 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3962).erase 8=mems 3706 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g24)
theorem g26 : Good adj 4 (mems 3966) := by
  have datum : Data adj (mems 3966) (mems 77824) (mems 256) (mems 65536) (fun i : V => if i.val=16 then mems 307329 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3966).erase 2=mems 3962 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g25)
theorem g27 : Good adj 4 (mems 3838) := by
  have datum : Data adj (mems 3838) (mems 77824) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3838).erase 2=mems 3834 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g6)
theorem g28 : Good adj 4 (mems 3306) := by
  have datum : Data adj (mems 3306) (mems 40960) (mems 1152) (mems 40960) (fun i : V => if i.val=13 then mems 312452 else if i.val=15 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g29 : Good adj 4 (mems 3322) := by
  have datum : Data adj (mems 3322) (mems 20480) (mems 2208) (mems 20480) (fun i : V => if i.val=12 then mems 182788 else if i.val=14 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3322).erase 4=mems 3306 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g28)
theorem g30 : Good adj 4 (mems 3578) := by
  have datum : Data adj (mems 3578) (mems 425984) (mems 0) (mems 262144) (fun i : V => if i.val=18 then mems 176641 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3578).erase 8=mems 3322 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g29)
theorem g31 : Good adj 4 (mems 3582) := by
  have datum : Data adj (mems 3582) (mems 77824) (mems 256) (mems 65536) (fun i : V => if i.val=16 then mems 176641 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3582).erase 2=mems 3578 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g30)
theorem g32 : Good adj 4 (mems 2802) := by
  have datum : Data adj (mems 2802) (mems 98304) (mems 2064) (mems 98304) (fun i : V => if i.val=15 then mems 78081 else if i.val=16 then mems 425989 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g33 : Good adj 4 (mems 2810) := by
  have datum : Data adj (mems 2810) (mems 24576) (mems 642) (mems 24576) (fun i : V => if i.val=13 then mems 312452 else if i.val=14 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2810).erase 3=mems 2802 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g32)
theorem g34 : Good adj 4 (mems 3066) := by
  have datum : Data adj (mems 3066) (mems 425984) (mems 0) (mems 131072) (fun i : V => if i.val=17 then mems 369665 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3066).erase 8=mems 2810 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g33)
theorem g35 : Good adj 4 (mems 3070) := by
  have datum : Data adj (mems 3070) (mems 77824) (mems 256) (mems 4096) (fun i : V => if i.val=12 then mems 369665 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3070).erase 2=mems 3066 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g34)
theorem g36 : Good adj 4 (mems 1770) := by
  have datum : Data adj (mems 1770) (mems 98304) (mems 1032) (mems 98304) (fun i : V => if i.val=15 then mems 78081 else if i.val=16 then mems 425989 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g37 : Good adj 4 (mems 1786) := by
  have datum : Data adj (mems 1786) (mems 20480) (mems 672) (mems 20480) (fun i : V => if i.val=12 then mems 182788 else if i.val=14 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1786).erase 4=mems 1770 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g36)
theorem g38 : Good adj 4 (mems 2042) := by
  have datum : Data adj (mems 2042) (mems 425984) (mems 0) (mems 262144) (fun i : V => if i.val=18 then mems 235521 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2042).erase 8=mems 1786 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g37)
theorem g39 : Good adj 4 (mems 2046) := by
  have datum : Data adj (mems 2046) (mems 77824) (mems 256) (mems 8192) (fun i : V => if i.val=13 then mems 235521 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2046).erase 2=mems 2042 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g38)
theorem s40 : Safe 4 (mems 4094) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4094) (mems 503808) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4094 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 503808) (mems 4094) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 503808).card+0 ≤ 41+(mems 0).card+(masks adj (mems 503808) (mems 4094)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 4094).erase 1=mems 4092 := by decide +kernel
      change Safe 4 ((mems 4094).erase (1 : V))
      rw [eq]; exact (fromGood g3)
    · intro _; have eq : (mems 4094).erase 2=mems 4090 := by decide +kernel
      change Safe 4 ((mems 4094).erase (2 : V))
      rw [eq]; exact (fromGood g7)
    · intro _; have eq : (mems 4094).erase 3=mems 4086 := by decide +kernel
      change Safe 4 ((mems 4094).erase (3 : V))
      rw [eq]; exact (fromGood g11)
    · intro _; have eq : (mems 4094).erase 4=mems 4078 := by decide +kernel
      change Safe 4 ((mems 4094).erase (4 : V))
      rw [eq]; exact (fromGood g15)
    · intro _; have eq : (mems 4094).erase 5=mems 4062 := by decide +kernel
      change Safe 4 ((mems 4094).erase (5 : V))
      rw [eq]; exact (fromGood g18)
    · intro _; have eq : (mems 4094).erase 6=mems 4030 := by decide +kernel
      change Safe 4 ((mems 4094).erase (6 : V))
      rw [eq]; exact (fromGood g22)
    · intro _; have eq : (mems 4094).erase 7=mems 3966 := by decide +kernel
      change Safe 4 ((mems 4094).erase (7 : V))
      rw [eq]; exact (fromGood g26)
    · intro _; have eq : (mems 4094).erase 8=mems 3838 := by decide +kernel
      change Safe 4 ((mems 4094).erase (8 : V))
      rw [eq]; exact (fromGood g27)
    · intro _; have eq : (mems 4094).erase 9=mems 3582 := by decide +kernel
      change Safe 4 ((mems 4094).erase (9 : V))
      rw [eq]; exact (fromGood g31)
    · intro _; have eq : (mems 4094).erase 10=mems 3070 := by decide +kernel
      change Safe 4 ((mems 4094).erase (10 : V))
      rw [eq]; exact (fromGood g35)
    · intro _; have eq : (mems 4094).erase 11=mems 2046 := by decide +kernel
      change Safe 4 ((mems 4094).erase (11 : V))
      rw [eq]; exact (fromGood g39)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g41 : Good adj 4 (mems 3505) := by
  have datum : Data adj (mems 3505) (mems 393216) (mems 33) (mems 393216) (fun i : V => if i.val=17 then mems 331817 else if i.val=18 then mems 143937 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g42 : Good adj 4 (mems 3569) := by
  have datum : Data adj (mems 3569) (mems 49152) (mems 3200) (mems 49152) (fun i : V => if i.val=14 then mems 563336 else if i.val=15 then mems 156162 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3569).erase 6=mems 3505 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g41)
theorem g43 : Good adj 4 (mems 4081) := by
  have datum : Data adj (mems 4081) (mems 851968) (mems 0) (mems 65536) (fun i : V => if i.val=16 then mems 933894 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4081).erase 9=mems 3569 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 datum (by decide +kernel) (eq.symm ▸ g42)
theorem g44 : Good adj 4 (mems 4089) := by
  have datum : Data adj (mems 4089) (mems 155648) (mems 512) (mems 8192) (fun i : V => if i.val=13 then mems 933894 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4089).erase 3=mems 4081 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g43)
theorem g45 : Good adj 4 (mems 3573) := by
  have datum : Data adj (mems 3573) (mems 77824) (mems 257) (mems 77824) (fun i : V => if i.val=12 then mems 466947 else if i.val=13 then mems 364553 else if i.val=16 then mems 176641 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3573).erase 2=mems 3569 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g42)
theorem g46 : Good adj 4 (mems 4085) := by
  have datum : Data adj (mems 4085) (mems 851968) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4085).erase 9=mems 3573 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 datum (by decide +kernel) (eq.symm ▸ g45)
theorem g47 : Good adj 4 (mems 3525) := by
  have datum : Data adj (mems 3525) (mems 196608) (mems 2049) (mems 196608) (fun i : V => if i.val=16 then mems 154144 else if i.val=17 then mems 104457 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g48 : Good adj 4 (mems 3557) := by
  have datum : Data adj (mems 3557) (mems 40960) (mems 1153) (mems 40960) (fun i : V => if i.val=13 then mems 299145 else if i.val=15 then mems 156162 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3557).erase 5=mems 3525 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g47)
theorem g49 : Good adj 4 (mems 4069) := by
  have datum : Data adj (mems 4069) (mems 851968) (mems 0) (mems 262144) (fun i : V => if i.val=18 then mems 729106 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4069).erase 9=mems 3557 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 datum (by decide +kernel) (eq.symm ▸ g48)
theorem g50 : Good adj 4 (mems 4077) := by
  have datum : Data adj (mems 4077) (mems 155648) (mems 512) (mems 16384) (fun i : V => if i.val=14 then mems 729106 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4077).erase 3=mems 4069 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g49)
theorem g51 : Good adj 4 (mems 3541) := by
  have datum : Data adj (mems 3541) (mems 20480) (mems 2432) (mems 20480) (fun i : V => if i.val=12 then mems 156162 else if i.val=14 then mems 563336 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3541).erase 4=mems 3525 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g47)
theorem g52 : Good adj 4 (mems 4053) := by
  have datum : Data adj (mems 4053) (mems 851968) (mems 0) (mems 524288) (fun i : V => if i.val=19 then mems 475170 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4053).erase 9=mems 3541 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 datum (by decide +kernel) (eq.symm ▸ g51)
theorem g53 : Good adj 4 (mems 4061) := by
  have datum : Data adj (mems 4061) (mems 155648) (mems 512) (mems 8192) (fun i : V => if i.val=13 then mems 475170 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4061).erase 3=mems 4053 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g52)
theorem g54 : Good adj 4 (mems 3509) := by
  have datum : Data adj (mems 3509) (mems 12288) (mems 385) (mems 12288) (fun i : V => if i.val=12 then mems 156162 else if i.val=13 then mems 299145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3509).erase 2=mems 3505 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g41)
theorem g55 : Good adj 4 (mems 4021) := by
  have datum : Data adj (mems 4021) (mems 851968) (mems 0) (mems 65536) (fun i : V => if i.val=16 then mems 925762 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4021).erase 9=mems 3509 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 datum (by decide +kernel) (eq.symm ▸ g54)
theorem g56 : Good adj 4 (mems 4029) := by
  have datum : Data adj (mems 4029) (mems 155648) (mems 512) (mems 16384) (fun i : V => if i.val=14 then mems 925762 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4029).erase 3=mems 4021 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g55)
theorem g57 : Good adj 4 (mems 3441) := by
  have datum : Data adj (mems 3441) (mems 49152) (mems 3072) (mems 49152) (fun i : V => if i.val=14 then mems 563336 else if i.val=15 then mems 156162 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g58 : Good adj 4 (mems 3445) := by
  have datum : Data adj (mems 3445) (mems 12288) (mems 321) (mems 12288) (fun i : V => if i.val=12 then mems 156162 else if i.val=13 then mems 299145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3445).erase 2=mems 3441 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g57)
theorem g59 : Good adj 4 (mems 3957) := by
  have datum : Data adj (mems 3957) (mems 851968) (mems 0) (mems 65536) (fun i : V => if i.val=16 then mems 811138 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3957).erase 9=mems 3445 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 datum (by decide +kernel) (eq.symm ▸ g58)
theorem g60 : Good adj 4 (mems 3965) := by
  have datum : Data adj (mems 3965) (mems 155648) (mems 512) (mems 131072) (fun i : V => if i.val=17 then mems 62080 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3965).erase 3=mems 3957 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g59)
theorem g61 : Good adj 4 (mems 3313) := by
  have datum : Data adj (mems 3313) (mems 540672) (mems 2176) (mems 540672) (fun i : V => if i.val=14 then mems 563336 else if i.val=19 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g62 : Good adj 4 (mems 3317) := by
  have datum : Data adj (mems 3317) (mems 12288) (mems 193) (mems 12288) (fun i : V => if i.val=12 then mems 156162 else if i.val=13 then mems 299145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3317).erase 2=mems 3313 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g61)
theorem g63 : Good adj 4 (mems 3829) := by
  have datum : Data adj (mems 3829) (mems 851968) (mems 0) (mems 262144) (fun i : V => if i.val=18 then mems 614658 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3829).erase 9=mems 3317 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 datum (by decide +kernel) (eq.symm ▸ g62)
theorem g64 : Good adj 4 (mems 3837) := by
  have datum : Data adj (mems 3837) (mems 155648) (mems 512) (mems 131072) (fun i : V => if i.val=17 then mems 614658 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3837).erase 3=mems 3829 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g63)
theorem g65 : Good adj 4 (mems 3581) := by
  have datum : Data adj (mems 3581) (mems 155648) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3581).erase 3=mems 3573 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g45)
theorem g66 : Good adj 4 (mems 2517) := by
  have datum : Data adj (mems 2517) (mems 81920) (mems 2304) (mems 81920) (fun i : V => if i.val=14 then mems 596232 else if i.val=16 then mems 154144 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g67 : Good adj 4 (mems 2549) := by
  have datum : Data adj (mems 2549) (mems 40960) (mems 145) (mems 40960) (fun i : V => if i.val=13 then mems 299145 else if i.val=15 then mems 156162 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2549).erase 5=mems 2517 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g66)
theorem g68 : Good adj 4 (mems 3061) := by
  have datum : Data adj (mems 3061) (mems 851968) (mems 0) (mems 524288) (fun i : V => if i.val=19 then mems 353282 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3061).erase 9=mems 2549 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 datum (by decide +kernel) (eq.symm ▸ g67)
theorem g69 : Good adj 4 (mems 3069) := by
  have datum : Data adj (mems 3069) (mems 155648) (mems 512) (mems 131072) (fun i : V => if i.val=17 then mems 353282 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3069).erase 3=mems 3061 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g68)
theorem g70 : Good adj 4 (mems 949) := by
  have datum : Data adj (mems 949) (mems 327680) (mems 33) (mems 327680) (fun i : V => if i.val=16 then mems 397409 else if i.val=18 then mems 104457 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g71 : Good adj 4 (mems 957) := by
  have datum : Data adj (mems 957) (mems 24576) (mems 896) (mems 24576) (fun i : V => if i.val=13 then mems 55936 else if i.val=14 then mems 537024 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 957).erase 3=mems 949 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g70)
theorem g72 : Good adj 4 (mems 1981) := by
  have datum : Data adj (mems 1981) (mems 659456) (mems 0) (mems 4096) (fun i : V => if i.val=12 then mems 739330 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1981).erase 10=mems 957 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 datum (by decide +kernel) (eq.symm ▸ g71)
theorem g73 : Good adj 4 (mems 2045) := by
  have datum : Data adj (mems 2045) (mems 114688) (mems 1024) (mems 32768) (fun i : V => if i.val=15 then mems 353282 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2045).erase 6=mems 1981 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g72)
theorem s74 : Safe 4 (mems 4093) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4093) (mems 1007616) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4093 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 1007616) (mems 4093) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 1007616).card+0 ≤ 41+(mems 0).card+(masks adj (mems 1007616) (mems 4093)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 4093).erase 0=mems 4092 := by decide +kernel
      change Safe 4 ((mems 4093).erase (0 : V))
      rw [eq]; exact (fromGood g3)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 4093).erase 2=mems 4089 := by decide +kernel
      change Safe 4 ((mems 4093).erase (2 : V))
      rw [eq]; exact (fromGood g44)
    · intro _; have eq : (mems 4093).erase 3=mems 4085 := by decide +kernel
      change Safe 4 ((mems 4093).erase (3 : V))
      rw [eq]; exact (fromGood g46)
    · intro _; have eq : (mems 4093).erase 4=mems 4077 := by decide +kernel
      change Safe 4 ((mems 4093).erase (4 : V))
      rw [eq]; exact (fromGood g50)
    · intro _; have eq : (mems 4093).erase 5=mems 4061 := by decide +kernel
      change Safe 4 ((mems 4093).erase (5 : V))
      rw [eq]; exact (fromGood g53)
    · intro _; have eq : (mems 4093).erase 6=mems 4029 := by decide +kernel
      change Safe 4 ((mems 4093).erase (6 : V))
      rw [eq]; exact (fromGood g56)
    · intro _; have eq : (mems 4093).erase 7=mems 3965 := by decide +kernel
      change Safe 4 ((mems 4093).erase (7 : V))
      rw [eq]; exact (fromGood g60)
    · intro _; have eq : (mems 4093).erase 8=mems 3837 := by decide +kernel
      change Safe 4 ((mems 4093).erase (8 : V))
      rw [eq]; exact (fromGood g64)
    · intro _; have eq : (mems 4093).erase 9=mems 3581 := by decide +kernel
      change Safe 4 ((mems 4093).erase (9 : V))
      rw [eq]; exact (fromGood g65)
    · intro _; have eq : (mems 4093).erase 10=mems 3069 := by decide +kernel
      change Safe 4 ((mems 4093).erase (10 : V))
      rw [eq]; exact (fromGood g69)
    · intro _; have eq : (mems 4093).erase 11=mems 2045 := by decide +kernel
      change Safe 4 ((mems 4093).erase (11 : V))
      rw [eq]; exact (fromGood g73)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g75 : Good adj 4 (mems 3826) := by
  have datum : Data adj (mems 3826) (mems 36864) (mems 2688) (mems 36864) (fun i : V => if i.val=12 then mems 182788 else if i.val=15 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3826).erase 1=mems 3824 := by decide +kernel
  exact .pivot _ _ _ _ _ 1 datum (by decide +kernel) (eq.symm ▸ g0)
theorem g76 : Good adj 4 (mems 3827) := by
  have datum : Data adj (mems 3827) (mems 1589248) (mems 0) (mems 16384) (fun i : V => if i.val=14 then mems 1642760 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3827).erase 0=mems 3826 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 datum (by decide +kernel) (eq.symm ▸ g75)
theorem g77 : Good adj 4 (mems 4083) := by
  have datum : Data adj (mems 4083) (mems 425984) (mems 1) (mems 131072) (fun i : V => if i.val=17 then mems 364553 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4083).erase 8=mems 3827 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g76)
theorem g78 : Good adj 4 (mems 3819) := by
  have datum : Data adj (mems 3819) (mems 1589248) (mems 0) (mems 16384) (fun i : V => if i.val=14 then mems 1646864 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3819).erase 0=mems 3818 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 datum (by decide +kernel) (eq.symm ▸ g5)
theorem g79 : Good adj 4 (mems 4075) := by
  have datum : Data adj (mems 4075) (mems 425984) (mems 1) (mems 262144) (fun i : V => if i.val=18 then mems 237585 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4075).erase 8=mems 3819 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g78)
theorem g80 : Good adj 4 (mems 3851) := by
  have datum : Data adj (mems 3851) (mems 393216) (mems 3) (mems 393216) (fun i : V => if i.val=17 then mems 274625 else if i.val=18 then mems 204819 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g81 : Good adj 4 (mems 3915) := by
  have datum : Data adj (mems 3915) (mems 49152) (mems 3584) (mems 49152) (fun i : V => if i.val=14 then mems 565392 else if i.val=15 then mems 154144 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3915).erase 6=mems 3851 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g80)
theorem g82 : Good adj 4 (mems 4043) := by
  have datum : Data adj (mems 4043) (mems 1245184) (mems 0) (mems 65536) (fun i : V => if i.val=16 then mems 1458212 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4043).erase 7=mems 3915 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 datum (by decide +kernel) (eq.symm ▸ g81)
theorem g83 : Good adj 4 (mems 4059) := by
  have datum : Data adj (mems 4059) (mems 282624) (mems 128) (mems 4096) (fun i : V => if i.val=12 then mems 835716 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4059).erase 4=mems 4043 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g82)
theorem g84 : Good adj 4 (mems 3771) := by
  have datum : Data adj (mems 3771) (mems 1589248) (mems 0) (mems 16384) (fun i : V => if i.val=14 then mems 1585472 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3771).erase 0=mems 3770 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 datum (by decide +kernel) (eq.symm ▸ g20)
theorem g85 : Good adj 4 (mems 4027) := by
  have datum : Data adj (mems 4027) (mems 425984) (mems 1) (mems 32768) (fun i : V => if i.val=15 then mems 405569 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4027).erase 8=mems 3771 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g84)
theorem g86 : Good adj 4 (mems 3947) := by
  have datum : Data adj (mems 3947) (mems 565248) (mems 0) (mems 8192) (fun i : V => if i.val=13 then mems 835716 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3947).erase 5=mems 3915 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g81)
theorem g87 : Good adj 4 (mems 3963) := by
  have datum : Data adj (mems 3963) (mems 282624) (mems 32) (mems 4096) (fun i : V => if i.val=12 then mems 835716 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3963).erase 4=mems 3947 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g86)
theorem g88 : Good adj 4 (mems 3835) := by
  have datum : Data adj (mems 3835) (mems 1589248) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3835).erase 0=mems 3834 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 datum (by decide +kernel) (eq.symm ▸ g6)
theorem g89 : Good adj 4 (mems 3571) := by
  have datum : Data adj (mems 3571) (mems 1085440) (mems 0) (mems 4096) (fun i : V => if i.val=12 then mems 1229316 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3571).erase 1=mems 3569 := by decide +kernel
  exact .pivot _ _ _ _ _ 1 datum (by decide +kernel) (eq.symm ▸ g42)
theorem g90 : Good adj 4 (mems 3579) := by
  have datum : Data adj (mems 3579) (mems 155648) (mems 2) (mems 8192) (fun i : V => if i.val=13 then mems 933894 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3579).erase 3=mems 3571 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g89)
theorem g91 : Good adj 4 (mems 947) := by
  have datum : Data adj (mems 947) (mems 294912) (mems 129) (mems 294912) (fun i : V => if i.val=15 then mems 274625 else if i.val=18 then mems 104457 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g92 : Good adj 4 (mems 955) := by
  have datum : Data adj (mems 955) (mems 147456) (mems 546) (mems 147456) (fun i : V => if i.val=14 then mems 661568 else if i.val=17 then mems 117760 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 955).erase 3=mems 947 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g91)
theorem g93 : Good adj 4 (mems 3003) := by
  have datum : Data adj (mems 3003) (mems 1318912) (mems 0) (mems 8192) (fun i : V => if i.val=13 then mems 1360900 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3003).erase 11=mems 955 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 datum (by decide +kernel) (eq.symm ▸ g92)
theorem g94 : Good adj 4 (mems 3067) := by
  have datum : Data adj (mems 3067) (mems 114688) (mems 2048) (mems 65536) (fun i : V => if i.val=16 then mems 706564 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3067).erase 6=mems 3003 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g93)
theorem g95 : Good adj 4 (mems 1979) := by
  have datum : Data adj (mems 1979) (mems 659456) (mems 0) (mems 4096) (fun i : V => if i.val=12 then mems 706564 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1979).erase 10=mems 955 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 datum (by decide +kernel) (eq.symm ▸ g92)
theorem g96 : Good adj 4 (mems 2043) := by
  have datum : Data adj (mems 2043) (mems 114688) (mems 1024) (mems 65536) (fun i : V => if i.val=16 then mems 706564 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2043).erase 6=mems 1979 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g95)
theorem s97 : Safe 4 (mems 4091) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4091) (mems 2015232) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4091 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 2015232) (mems 4091) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 2015232).card+0 ≤ 41+(mems 0).card+(masks adj (mems 2015232) (mems 4091)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 4091).erase 0=mems 4090 := by decide +kernel
      change Safe 4 ((mems 4091).erase (0 : V))
      rw [eq]; exact (fromGood g7)
    · intro _; have eq : (mems 4091).erase 1=mems 4089 := by decide +kernel
      change Safe 4 ((mems 4091).erase (1 : V))
      rw [eq]; exact (fromGood g44)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 4091).erase 3=mems 4083 := by decide +kernel
      change Safe 4 ((mems 4091).erase (3 : V))
      rw [eq]; exact (fromGood g77)
    · intro _; have eq : (mems 4091).erase 4=mems 4075 := by decide +kernel
      change Safe 4 ((mems 4091).erase (4 : V))
      rw [eq]; exact (fromGood g79)
    · intro _; have eq : (mems 4091).erase 5=mems 4059 := by decide +kernel
      change Safe 4 ((mems 4091).erase (5 : V))
      rw [eq]; exact (fromGood g83)
    · intro _; have eq : (mems 4091).erase 6=mems 4027 := by decide +kernel
      change Safe 4 ((mems 4091).erase (6 : V))
      rw [eq]; exact (fromGood g85)
    · intro _; have eq : (mems 4091).erase 7=mems 3963 := by decide +kernel
      change Safe 4 ((mems 4091).erase (7 : V))
      rw [eq]; exact (fromGood g87)
    · intro _; have eq : (mems 4091).erase 8=mems 3835 := by decide +kernel
      change Safe 4 ((mems 4091).erase (8 : V))
      rw [eq]; exact (fromGood g88)
    · intro _; have eq : (mems 4091).erase 9=mems 3579 := by decide +kernel
      change Safe 4 ((mems 4091).erase (9 : V))
      rw [eq]; exact (fromGood g90)
    · intro _; have eq : (mems 4091).erase 10=mems 3067 := by decide +kernel
      change Safe 4 ((mems 4091).erase (10 : V))
      rw [eq]; exact (fromGood g94)
    · intro _; have eq : (mems 4091).erase 11=mems 2043 := by decide +kernel
      change Safe 4 ((mems 4091).erase (11 : V))
      rw [eq]; exact (fromGood g96)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g98 : Good adj 4 (mems 3909) := by
  have datum : Data adj (mems 3909) (mems 327680) (mems 1025) (mems 327680) (fun i : V => if i.val=16 then mems 282784 else if i.val=18 then mems 107537 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g99 : Good adj 4 (mems 3911) := by
  have datum : Data adj (mems 3911) (mems 36864) (mems 2561) (mems 36864) (fun i : V => if i.val=12 then mems 172561 else if i.val=15 then mems 154144 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3911).erase 1=mems 3909 := by decide +kernel
  exact .pivot _ _ _ _ _ 1 datum (by decide +kernel) (eq.symm ▸ g98)
theorem g100 : Good adj 4 (mems 4039) := by
  have datum : Data adj (mems 4039) (mems 1245184) (mems 0) (mems 131072) (fun i : V => if i.val=17 then mems 1380392 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4039).erase 7=mems 3911 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 datum (by decide +kernel) (eq.symm ▸ g99)
theorem g101 : Good adj 4 (mems 4071) := by
  have datum : Data adj (mems 4071) (mems 565248) (mems 128) (mems 8192) (fun i : V => if i.val=13 then mems 823432 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4071).erase 5=mems 4039 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g100)
theorem g102 : Good adj 4 (mems 4055) := by
  have datum : Data adj (mems 4055) (mems 282624) (mems 128) (mems 16384) (fun i : V => if i.val=14 then mems 823432 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4055).erase 4=mems 4039 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g100)
theorem g103 : Good adj 4 (mems 951) := by
  have datum : Data adj (mems 951) (mems 36864) (mems 641) (mems 36864) (fun i : V => if i.val=12 then mems 59008 else if i.val=15 then mems 143937 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 951).erase 1=mems 949 := by decide +kernel
  exact .pivot _ _ _ _ _ 1 datum (by decide +kernel) (eq.symm ▸ g70)
theorem g104 : Good adj 4 (mems 2999) := by
  have datum : Data adj (mems 2999) (mems 1318912) (mems 0) (mems 8192) (fun i : V => if i.val=13 then mems 1410056 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2999).erase 11=mems 951 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 datum (by decide +kernel) (eq.symm ▸ g103)
theorem g105 : Good adj 4 (mems 4023) := by
  have datum : Data adj (mems 4023) (mems 659456) (mems 2048) (mems 131072) (fun i : V => if i.val=17 then mems 628744 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4023).erase 10=mems 2999 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 datum (by decide +kernel) (eq.symm ▸ g104)
theorem g106 : Good adj 4 (mems 3959) := by
  have datum : Data adj (mems 3959) (mems 1085440) (mems 512) (mems 1048576) (fun i : V => if i.val=20 then mems 62080 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3959).erase 1=mems 3957 := by decide +kernel
  exact .pivot _ _ _ _ _ 1 datum (by decide +kernel) (eq.symm ▸ g59)
theorem g107 : Good adj 4 (mems 3831) := by
  have datum : Data adj (mems 3831) (mems 77824) (mems 1) (mems 8192) (fun i : V => if i.val=13 then mems 364553 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3831).erase 2=mems 3827 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g76)
theorem g108 : Good adj 4 (mems 3575) := by
  have datum : Data adj (mems 3575) (mems 1085440) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3575).erase 1=mems 3573 := by decide +kernel
  exact .pivot _ _ _ _ _ 1 datum (by decide +kernel) (eq.symm ▸ g45)
theorem g109 : Good adj 4 (mems 3063) := by
  have datum : Data adj (mems 3063) (mems 114688) (mems 2048) (mems 16384) (fun i : V => if i.val=14 then mems 628744 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3063).erase 6=mems 2999 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g104)
theorem g110 : Good adj 4 (mems 1509) := by
  have datum : Data adj (mems 1509) (mems 98304) (mems 1025) (mems 98304) (fun i : V => if i.val=15 then mems 204819 else if i.val=16 then mems 170497 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g111 : Good adj 4 (mems 1525) := by
  have datum : Data adj (mems 1525) (mems 20480) (mems 416) (mems 20480) (fun i : V => if i.val=12 then mems 156162 else if i.val=14 then mems 563336 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1525).erase 4=mems 1509 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g110)
theorem g112 : Good adj 4 (mems 2037) := by
  have datum : Data adj (mems 2037) (mems 851968) (mems 0) (mems 262144) (fun i : V => if i.val=18 then mems 628744 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2037).erase 9=mems 1525 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 datum (by decide +kernel) (eq.symm ▸ g111)
theorem g113 : Good adj 4 (mems 2039) := by
  have datum : Data adj (mems 2039) (mems 1085440) (mems 512) (mems 1048576) (fun i : V => if i.val=20 then mems 186880 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2039).erase 1=mems 2037 := by decide +kernel
  exact .pivot _ _ _ _ _ 1 datum (by decide +kernel) (eq.symm ▸ g112)
theorem s114 : Safe 4 (mems 4087) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4087) (mems 1937408) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4087 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 1937408) (mems 4087) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 1937408).card+0 ≤ 41+(mems 0).card+(masks adj (mems 1937408) (mems 4087)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 4087).erase 0=mems 4086 := by decide +kernel
      change Safe 4 ((mems 4087).erase (0 : V))
      rw [eq]; exact (fromGood g11)
    · intro _; have eq : (mems 4087).erase 1=mems 4085 := by decide +kernel
      change Safe 4 ((mems 4087).erase (1 : V))
      rw [eq]; exact (fromGood g46)
    · intro _; have eq : (mems 4087).erase 2=mems 4083 := by decide +kernel
      change Safe 4 ((mems 4087).erase (2 : V))
      rw [eq]; exact (fromGood g77)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 4087).erase 4=mems 4071 := by decide +kernel
      change Safe 4 ((mems 4087).erase (4 : V))
      rw [eq]; exact (fromGood g101)
    · intro _; have eq : (mems 4087).erase 5=mems 4055 := by decide +kernel
      change Safe 4 ((mems 4087).erase (5 : V))
      rw [eq]; exact (fromGood g102)
    · intro _; have eq : (mems 4087).erase 6=mems 4023 := by decide +kernel
      change Safe 4 ((mems 4087).erase (6 : V))
      rw [eq]; exact (fromGood g105)
    · intro _; have eq : (mems 4087).erase 7=mems 3959 := by decide +kernel
      change Safe 4 ((mems 4087).erase (7 : V))
      rw [eq]; exact (fromGood g106)
    · intro _; have eq : (mems 4087).erase 8=mems 3831 := by decide +kernel
      change Safe 4 ((mems 4087).erase (8 : V))
      rw [eq]; exact (fromGood g107)
    · intro _; have eq : (mems 4087).erase 9=mems 3575 := by decide +kernel
      change Safe 4 ((mems 4087).erase (9 : V))
      rw [eq]; exact (fromGood g108)
    · intro _; have eq : (mems 4087).erase 10=mems 3063 := by decide +kernel
      change Safe 4 ((mems 4087).erase (10 : V))
      rw [eq]; exact (fromGood g109)
    · intro _; have eq : (mems 4087).erase 11=mems 2039 := by decide +kernel
      change Safe 4 ((mems 4087).erase (11 : V))
      rw [eq]; exact (fromGood g113)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g115 : Good adj 4 (mems 3919) := by
  have datum : Data adj (mems 3919) (mems 77824) (mems 257) (mems 77824) (fun i : V => if i.val=12 then mems 237585 else if i.val=13 then mems 462881 else if i.val=16 then mems 307329 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3919).erase 2=mems 3915 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g81)
theorem g116 : Good adj 4 (mems 4047) := by
  have datum : Data adj (mems 4047) (mems 1245184) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4047).erase 7=mems 3919 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 datum (by decide +kernel) (eq.symm ▸ g115)
theorem g117 : Good adj 4 (mems 3855) := by
  have datum : Data adj (mems 3855) (mems 12288) (mems 769) (mems 12288) (fun i : V => if i.val=12 then mems 172561 else if i.val=13 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3855).erase 2=mems 3851 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g80)
theorem g118 : Good adj 4 (mems 3983) := by
  have datum : Data adj (mems 3983) (mems 1245184) (mems 0) (mems 65536) (fun i : V => if i.val=16 then mems 1445984 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3983).erase 7=mems 3855 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 datum (by decide +kernel) (eq.symm ▸ g117)
theorem g119 : Good adj 4 (mems 4015) := by
  have datum : Data adj (mems 4015) (mems 565248) (mems 128) (mems 32768) (fun i : V => if i.val=15 then mems 798912 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4015).erase 5=mems 3983 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g118)
theorem g120 : Good adj 4 (mems 3951) := by
  have datum : Data adj (mems 3951) (mems 565248) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3951).erase 5=mems 3919 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g115)
theorem g121 : Good adj 4 (mems 3823) := by
  have datum : Data adj (mems 3823) (mems 77824) (mems 1) (mems 4096) (fun i : V => if i.val=12 then mems 237585 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3823).erase 2=mems 3819 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g78)
theorem g122 : Good adj 4 (mems 3403) := by
  have datum : Data adj (mems 3403) (mems 49152) (mems 3072) (mems 49152) (fun i : V => if i.val=14 then mems 565392 else if i.val=15 then mems 154144 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g123 : Good adj 4 (mems 3407) := by
  have datum : Data adj (mems 3407) (mems 12288) (mems 321) (mems 12288) (fun i : V => if i.val=12 then mems 172561 else if i.val=13 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3407).erase 2=mems 3403 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g122)
theorem g124 : Good adj 4 (mems 3535) := by
  have datum : Data adj (mems 3535) (mems 1245184) (mems 0) (mems 65536) (fun i : V => if i.val=16 then mems 1200672 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3535).erase 7=mems 3407 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 datum (by decide +kernel) (eq.symm ▸ g123)
theorem g125 : Good adj 4 (mems 3567) := by
  have datum : Data adj (mems 3567) (mems 565248) (mems 128) (mems 524288) (fun i : V => if i.val=19 then mems 62080 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3567).erase 5=mems 3535 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g124)
theorem g126 : Good adj 4 (mems 2887) := by
  have datum : Data adj (mems 2887) (mems 98304) (mems 2049) (mems 98304) (fun i : V => if i.val=15 then mems 202785 else if i.val=16 then mems 299145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g127 : Good adj 4 (mems 2895) := by
  have datum : Data adj (mems 2895) (mems 24576) (mems 770) (mems 24576) (fun i : V => if i.val=13 then mems 282784 else if i.val=14 then mems 565392 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2895).erase 3=mems 2887 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g126)
theorem g128 : Good adj 4 (mems 3023) := by
  have datum : Data adj (mems 3023) (mems 1245184) (mems 0) (mems 131072) (fun i : V => if i.val=17 then mems 1156112 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3023).erase 7=mems 2895 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 datum (by decide +kernel) (eq.symm ▸ g127)
theorem g129 : Good adj 4 (mems 3055) := by
  have datum : Data adj (mems 3055) (mems 565248) (mems 128) (mems 524288) (fun i : V => if i.val=19 then mems 320640 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3055).erase 5=mems 3023 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g128)
theorem g130 : Good adj 4 (mems 911) := by
  have datum : Data adj (mems 911) (mems 196608) (mems 3) (mems 196608) (fun i : V => if i.val=16 then mems 397409 else if i.val=17 then mems 107537 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g131 : Good adj 4 (mems 943) := by
  have datum : Data adj (mems 943) (mems 40960) (mems 641) (mems 40960) (fun i : V => if i.val=13 then mems 55936 else if i.val=15 then mems 143937 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 943).erase 5=mems 911 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g130)
theorem g132 : Good adj 4 (mems 1967) := by
  have datum : Data adj (mems 1967) (mems 659456) (mems 0) (mems 4096) (fun i : V => if i.val=12 then mems 755728 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1967).erase 10=mems 943 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 datum (by decide +kernel) (eq.symm ▸ g131)
theorem g133 : Good adj 4 (mems 2031) := by
  have datum : Data adj (mems 2031) (mems 114688) (mems 1024) (mems 16384) (fun i : V => if i.val=14 then mems 755728 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2031).erase 6=mems 1967 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g132)
theorem s134 : Safe 4 (mems 4079) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4079) (mems 1810432) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4079 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 1810432) (mems 4079) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 1810432).card+0 ≤ 41+(mems 0).card+(masks adj (mems 1810432) (mems 4079)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 4079).erase 0=mems 4078 := by decide +kernel
      change Safe 4 ((mems 4079).erase (0 : V))
      rw [eq]; exact (fromGood g15)
    · intro _; have eq : (mems 4079).erase 1=mems 4077 := by decide +kernel
      change Safe 4 ((mems 4079).erase (1 : V))
      rw [eq]; exact (fromGood g50)
    · intro _; have eq : (mems 4079).erase 2=mems 4075 := by decide +kernel
      change Safe 4 ((mems 4079).erase (2 : V))
      rw [eq]; exact (fromGood g79)
    · intro _; have eq : (mems 4079).erase 3=mems 4071 := by decide +kernel
      change Safe 4 ((mems 4079).erase (3 : V))
      rw [eq]; exact (fromGood g101)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 4079).erase 5=mems 4047 := by decide +kernel
      change Safe 4 ((mems 4079).erase (5 : V))
      rw [eq]; exact (fromGood g116)
    · intro _; have eq : (mems 4079).erase 6=mems 4015 := by decide +kernel
      change Safe 4 ((mems 4079).erase (6 : V))
      rw [eq]; exact (fromGood g119)
    · intro _; have eq : (mems 4079).erase 7=mems 3951 := by decide +kernel
      change Safe 4 ((mems 4079).erase (7 : V))
      rw [eq]; exact (fromGood g120)
    · intro _; have eq : (mems 4079).erase 8=mems 3823 := by decide +kernel
      change Safe 4 ((mems 4079).erase (8 : V))
      rw [eq]; exact (fromGood g121)
    · intro _; have eq : (mems 4079).erase 9=mems 3567 := by decide +kernel
      change Safe 4 ((mems 4079).erase (9 : V))
      rw [eq]; exact (fromGood g125)
    · intro _; have eq : (mems 4079).erase 10=mems 3055 := by decide +kernel
      change Safe 4 ((mems 4079).erase (10 : V))
      rw [eq]; exact (fromGood g129)
    · intro _; have eq : (mems 4079).erase 11=mems 2031 := by decide +kernel
      change Safe 4 ((mems 4079).erase (11 : V))
      rw [eq]; exact (fromGood g133)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g135 : Good adj 4 (mems 927) := by
  have datum : Data adj (mems 927) (mems 20480) (mems 896) (mems 20480) (fun i : V => if i.val=12 then mems 59008 else if i.val=14 then mems 537024 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 927).erase 4=mems 911 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g130)
theorem g136 : Good adj 4 (mems 2975) := by
  have datum : Data adj (mems 2975) (mems 1318912) (mems 0) (mems 8192) (fun i : V => if i.val=13 then mems 1393696 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2975).erase 11=mems 927 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 datum (by decide +kernel) (eq.symm ▸ g135)
theorem g137 : Good adj 4 (mems 3999) := by
  have datum : Data adj (mems 3999) (mems 659456) (mems 2048) (mems 524288) (fun i : V => if i.val=19 then mems 219168 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3999).erase 10=mems 2975 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 datum (by decide +kernel) (eq.symm ▸ g136)
theorem g138 : Good adj 4 (mems 3935) := by
  have datum : Data adj (mems 3935) (mems 282624) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3935).erase 4=mems 3919 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g115)
theorem g139 : Good adj 4 (mems 3659) := by
  have datum : Data adj (mems 3659) (mems 540672) (mems 2050) (mems 540672) (fun i : V => if i.val=14 then mems 565392 else if i.val=19 then mems 88352 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g140 : Good adj 4 (mems 3663) := by
  have datum : Data adj (mems 3663) (mems 12288) (mems 577) (mems 12288) (fun i : V => if i.val=12 then mems 172561 else if i.val=13 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3663).erase 2=mems 3659 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g139)
theorem g141 : Good adj 4 (mems 3791) := by
  have datum : Data adj (mems 3791) (mems 1245184) (mems 0) (mems 131072) (fun i : V => if i.val=17 then mems 1134880 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3791).erase 7=mems 3663 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 datum (by decide +kernel) (eq.symm ▸ g140)
theorem g142 : Good adj 4 (mems 3807) := by
  have datum : Data adj (mems 3807) (mems 282624) (mems 128) (mems 262144) (fun i : V => if i.val=18 then mems 553344 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3807).erase 4=mems 3791 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g141)
theorem g143 : Good adj 4 (mems 3551) := by
  have datum : Data adj (mems 3551) (mems 282624) (mems 128) (mems 262144) (fun i : V => if i.val=18 then mems 62080 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3551).erase 4=mems 3535 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g124)
theorem g144 : Good adj 4 (mems 3039) := by
  have datum : Data adj (mems 3039) (mems 114688) (mems 2048) (mems 32768) (fun i : V => if i.val=15 then mems 219168 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3039).erase 6=mems 2975 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g136)
theorem g145 : Good adj 4 (mems 1869) := by
  have datum : Data adj (mems 1869) (mems 81920) (mems 1280) (mems 81920) (fun i : V => if i.val=14 then mems 598290 else if i.val=16 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g146 : Good adj 4 (mems 1871) := by
  have datum : Data adj (mems 1871) (mems 36864) (mems 521) (mems 36864) (fun i : V => if i.val=12 then mems 172561 else if i.val=15 then mems 154144 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1871).erase 1=mems 1869 := by decide +kernel
  exact .pivot _ _ _ _ _ 1 datum (by decide +kernel) (eq.symm ▸ g145)
theorem g147 : Good adj 4 (mems 1999) := by
  have datum : Data adj (mems 1999) (mems 1245184) (mems 0) (mems 1048576) (fun i : V => if i.val=20 then mems 219168 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1999).erase 7=mems 1871 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 datum (by decide +kernel) (eq.symm ▸ g146)
theorem g148 : Good adj 4 (mems 2015) := by
  have datum : Data adj (mems 2015) (mems 282624) (mems 128) (mems 262144) (fun i : V => if i.val=18 then mems 219168 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2015).erase 4=mems 1999 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g147)
theorem s149 : Safe 4 (mems 4063) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4063) (mems 1527808) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4063 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 1527808) (mems 4063) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 1527808).card+0 ≤ 41+(mems 0).card+(masks adj (mems 1527808) (mems 4063)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 4063).erase 0=mems 4062 := by decide +kernel
      change Safe 4 ((mems 4063).erase (0 : V))
      rw [eq]; exact (fromGood g18)
    · intro _; have eq : (mems 4063).erase 1=mems 4061 := by decide +kernel
      change Safe 4 ((mems 4063).erase (1 : V))
      rw [eq]; exact (fromGood g53)
    · intro _; have eq : (mems 4063).erase 2=mems 4059 := by decide +kernel
      change Safe 4 ((mems 4063).erase (2 : V))
      rw [eq]; exact (fromGood g83)
    · intro _; have eq : (mems 4063).erase 3=mems 4055 := by decide +kernel
      change Safe 4 ((mems 4063).erase (3 : V))
      rw [eq]; exact (fromGood g102)
    · intro _; have eq : (mems 4063).erase 4=mems 4047 := by decide +kernel
      change Safe 4 ((mems 4063).erase (4 : V))
      rw [eq]; exact (fromGood g116)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 4063).erase 6=mems 3999 := by decide +kernel
      change Safe 4 ((mems 4063).erase (6 : V))
      rw [eq]; exact (fromGood g137)
    · intro _; have eq : (mems 4063).erase 7=mems 3935 := by decide +kernel
      change Safe 4 ((mems 4063).erase (7 : V))
      rw [eq]; exact (fromGood g138)
    · intro _; have eq : (mems 4063).erase 8=mems 3807 := by decide +kernel
      change Safe 4 ((mems 4063).erase (8 : V))
      rw [eq]; exact (fromGood g142)
    · intro _; have eq : (mems 4063).erase 9=mems 3551 := by decide +kernel
      change Safe 4 ((mems 4063).erase (9 : V))
      rw [eq]; exact (fromGood g143)
    · intro _; have eq : (mems 4063).erase 10=mems 3039 := by decide +kernel
      change Safe 4 ((mems 4063).erase (10 : V))
      rw [eq]; exact (fromGood g144)
    · intro _; have eq : (mems 4063).erase 11=mems 2015 := by decide +kernel
      change Safe 4 ((mems 4063).erase (11 : V))
      rw [eq]; exact (fromGood g148)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g150 : Good adj 4 (mems 3887) := by
  have datum : Data adj (mems 3887) (mems 565248) (mems 0) (mems 32768) (fun i : V => if i.val=15 then mems 798912 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3887).erase 5=mems 3855 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g117)
theorem g151 : Good adj 4 (mems 3903) := by
  have datum : Data adj (mems 3903) (mems 282624) (mems 32) (mems 16384) (fun i : V => if i.val=14 then mems 798912 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3903).erase 4=mems 3887 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g150)
theorem g152 : Good adj 4 (mems 3775) := by
  have datum : Data adj (mems 3775) (mems 77824) (mems 1) (mems 65536) (fun i : V => if i.val=16 then mems 405569 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3775).erase 2=mems 3771 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g84)
theorem g153 : Good adj 4 (mems 443) := by
  have datum : Data adj (mems 443) (mems 147456) (mems 34) (mems 147456) (fun i : V => if i.val=14 then mems 661568 else if i.val=17 then mems 117760 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g154 : Good adj 4 (mems 447) := by
  have datum : Data adj (mems 447) (mems 12288) (mems 385) (mems 12288) (fun i : V => if i.val=12 then mems 59008 else if i.val=13 then mems 55936 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 447).erase 2=mems 443 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g153)
theorem g155 : Good adj 4 (mems 2495) := by
  have datum : Data adj (mems 2495) (mems 1318912) (mems 0) (mems 262144) (fun i : V => if i.val=18 then mems 1107456 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2495).erase 11=mems 447 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 datum (by decide +kernel) (eq.symm ▸ g154)
theorem g156 : Good adj 4 (mems 3519) := by
  have datum : Data adj (mems 3519) (mems 659456) (mems 2048) (mems 524288) (fun i : V => if i.val=19 then mems 186880 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3519).erase 10=mems 2495 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 datum (by decide +kernel) (eq.symm ▸ g155)
theorem g157 : Good adj 4 (mems 959) := by
  have datum : Data adj (mems 959) (mems 77824) (mems 257) (mems 77824) (fun i : V => if i.val=12 then mems 369665 else if i.val=13 then mems 235521 else if i.val=16 then mems 405569 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 959).erase 2=mems 955 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g92)
theorem g158 : Good adj 4 (mems 3007) := by
  have datum : Data adj (mems 3007) (mems 1318912) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3007).erase 11=mems 959 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 datum (by decide +kernel) (eq.symm ▸ g157)
theorem g159 : Good adj 4 (mems 1983) := by
  have datum : Data adj (mems 1983) (mems 659456) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1983).erase 10=mems 959 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 datum (by decide +kernel) (eq.symm ▸ g157)
theorem s160 : Safe 4 (mems 4031) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4031) (mems 1978368) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4031 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 1978368) (mems 4031) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 1978368).card+0 ≤ 41+(mems 0).card+(masks adj (mems 1978368) (mems 4031)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 4031).erase 0=mems 4030 := by decide +kernel
      change Safe 4 ((mems 4031).erase (0 : V))
      rw [eq]; exact (fromGood g22)
    · intro _; have eq : (mems 4031).erase 1=mems 4029 := by decide +kernel
      change Safe 4 ((mems 4031).erase (1 : V))
      rw [eq]; exact (fromGood g56)
    · intro _; have eq : (mems 4031).erase 2=mems 4027 := by decide +kernel
      change Safe 4 ((mems 4031).erase (2 : V))
      rw [eq]; exact (fromGood g85)
    · intro _; have eq : (mems 4031).erase 3=mems 4023 := by decide +kernel
      change Safe 4 ((mems 4031).erase (3 : V))
      rw [eq]; exact (fromGood g105)
    · intro _; have eq : (mems 4031).erase 4=mems 4015 := by decide +kernel
      change Safe 4 ((mems 4031).erase (4 : V))
      rw [eq]; exact (fromGood g119)
    · intro _; have eq : (mems 4031).erase 5=mems 3999 := by decide +kernel
      change Safe 4 ((mems 4031).erase (5 : V))
      rw [eq]; exact (fromGood g137)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 4031).erase 7=mems 3903 := by decide +kernel
      change Safe 4 ((mems 4031).erase (7 : V))
      rw [eq]; exact (fromGood g151)
    · intro _; have eq : (mems 4031).erase 8=mems 3775 := by decide +kernel
      change Safe 4 ((mems 4031).erase (8 : V))
      rw [eq]; exact (fromGood g152)
    · intro _; have eq : (mems 4031).erase 9=mems 3519 := by decide +kernel
      change Safe 4 ((mems 4031).erase (9 : V))
      rw [eq]; exact (fromGood g156)
    · intro _; have eq : (mems 4031).erase 10=mems 3007 := by decide +kernel
      change Safe 4 ((mems 4031).erase (10 : V))
      rw [eq]; exact (fromGood g158)
    · intro _; have eq : (mems 4031).erase 11=mems 1983 := by decide +kernel
      change Safe 4 ((mems 4031).erase (11 : V))
      rw [eq]; exact (fromGood g159)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g161 : Good adj 4 (mems 3707) := by
  have datum : Data adj (mems 3707) (mems 1589248) (mems 0) (mems 1048576) (fun i : V => if i.val=20 then mems 553344 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3707).erase 0=mems 3706 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 datum (by decide +kernel) (eq.symm ▸ g24)
theorem g162 : Good adj 4 (mems 3711) := by
  have datum : Data adj (mems 3711) (mems 77824) (mems 1) (mems 65536) (fun i : V => if i.val=16 then mems 307329 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3711).erase 2=mems 3707 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g161)
theorem g163 : Good adj 4 (mems 3439) := by
  have datum : Data adj (mems 3439) (mems 565248) (mems 0) (mems 524288) (fun i : V => if i.val=19 then mems 62080 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3439).erase 5=mems 3407 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g123)
theorem g164 : Good adj 4 (mems 3455) := by
  have datum : Data adj (mems 3455) (mems 282624) (mems 32) (mems 262144) (fun i : V => if i.val=18 then mems 62080 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3455).erase 4=mems 3439 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g163)
theorem g165 : Good adj 4 (mems 2911) := by
  have datum : Data adj (mems 2911) (mems 282624) (mems 0) (mems 4096) (fun i : V => if i.val=12 then mems 320640 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2911).erase 4=mems 2895 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g127)
theorem g166 : Good adj 4 (mems 2943) := by
  have datum : Data adj (mems 2943) (mems 565248) (mems 16) (mems 524288) (fun i : V => if i.val=19 then mems 320640 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2943).erase 5=mems 2911 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g165)
theorem g167 : Good adj 4 (mems 1903) := by
  have datum : Data adj (mems 1903) (mems 565248) (mems 0) (mems 8192) (fun i : V => if i.val=13 then mems 579712 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1903).erase 5=mems 1871 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g146)
theorem g168 : Good adj 4 (mems 1919) := by
  have datum : Data adj (mems 1919) (mems 282624) (mems 32) (mems 262144) (fun i : V => if i.val=18 then mems 219168 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1919).erase 4=mems 1903 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g167)
theorem s169 : Safe 4 (mems 3967) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 3967) (mems 847872) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 3967 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 847872) (mems 3967) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 847872).card+0 ≤ 41+(mems 0).card+(masks adj (mems 847872) (mems 3967)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 3967).erase 0=mems 3966 := by decide +kernel
      change Safe 4 ((mems 3967).erase (0 : V))
      rw [eq]; exact (fromGood g26)
    · intro _; have eq : (mems 3967).erase 1=mems 3965 := by decide +kernel
      change Safe 4 ((mems 3967).erase (1 : V))
      rw [eq]; exact (fromGood g60)
    · intro _; have eq : (mems 3967).erase 2=mems 3963 := by decide +kernel
      change Safe 4 ((mems 3967).erase (2 : V))
      rw [eq]; exact (fromGood g87)
    · intro _; have eq : (mems 3967).erase 3=mems 3959 := by decide +kernel
      change Safe 4 ((mems 3967).erase (3 : V))
      rw [eq]; exact (fromGood g106)
    · intro _; have eq : (mems 3967).erase 4=mems 3951 := by decide +kernel
      change Safe 4 ((mems 3967).erase (4 : V))
      rw [eq]; exact (fromGood g120)
    · intro _; have eq : (mems 3967).erase 5=mems 3935 := by decide +kernel
      change Safe 4 ((mems 3967).erase (5 : V))
      rw [eq]; exact (fromGood g138)
    · intro _; have eq : (mems 3967).erase 6=mems 3903 := by decide +kernel
      change Safe 4 ((mems 3967).erase (6 : V))
      rw [eq]; exact (fromGood g151)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 3967).erase 8=mems 3711 := by decide +kernel
      change Safe 4 ((mems 3967).erase (8 : V))
      rw [eq]; exact (fromGood g162)
    · intro _; have eq : (mems 3967).erase 9=mems 3455 := by decide +kernel
      change Safe 4 ((mems 3967).erase (9 : V))
      rw [eq]; exact (fromGood g164)
    · intro _; have eq : (mems 3967).erase 10=mems 2943 := by decide +kernel
      change Safe 4 ((mems 3967).erase (10 : V))
      rw [eq]; exact (fromGood g166)
    · intro _; have eq : (mems 3967).erase 11=mems 1919 := by decide +kernel
      change Safe 4 ((mems 3967).erase (11 : V))
      rw [eq]; exact (fromGood g168)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g170 : Good adj 4 (mems 3323) := by
  have datum : Data adj (mems 3323) (mems 1589248) (mems 0) (mems 524288) (fun i : V => if i.val=19 then mems 1078016 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3323).erase 0=mems 3322 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 datum (by decide +kernel) (eq.symm ▸ g29)
theorem g171 : Good adj 4 (mems 3327) := by
  have datum : Data adj (mems 3327) (mems 77824) (mems 1) (mems 65536) (fun i : V => if i.val=16 then mems 176641 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3327).erase 2=mems 3323 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g170)
theorem g172 : Good adj 4 (mems 2811) := by
  have datum : Data adj (mems 2811) (mems 1589248) (mems 0) (mems 524288) (fun i : V => if i.val=19 then mems 1139968 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2811).erase 0=mems 2810 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 datum (by decide +kernel) (eq.symm ▸ g33)
theorem g173 : Good adj 4 (mems 2815) := by
  have datum : Data adj (mems 2815) (mems 77824) (mems 1) (mems 4096) (fun i : V => if i.val=12 then mems 369665 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2815).erase 2=mems 2811 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g172)
theorem g174 : Good adj 4 (mems 1787) := by
  have datum : Data adj (mems 1787) (mems 1589248) (mems 0) (mems 1048576) (fun i : V => if i.val=20 then mems 612608 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1787).erase 0=mems 1786 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 datum (by decide +kernel) (eq.symm ▸ g37)
theorem g175 : Good adj 4 (mems 1791) := by
  have datum : Data adj (mems 1791) (mems 77824) (mems 1) (mems 8192) (fun i : V => if i.val=13 then mems 235521 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1791).erase 2=mems 1787 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g174)
theorem s176 : Safe 4 (mems 3839) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 3839) (mems 1667072) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 3839 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 1667072) (mems 3839) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 1667072).card+0 ≤ 41+(mems 0).card+(masks adj (mems 1667072) (mems 3839)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 3839).erase 0=mems 3838 := by decide +kernel
      change Safe 4 ((mems 3839).erase (0 : V))
      rw [eq]; exact (fromGood g27)
    · intro _; have eq : (mems 3839).erase 1=mems 3837 := by decide +kernel
      change Safe 4 ((mems 3839).erase (1 : V))
      rw [eq]; exact (fromGood g64)
    · intro _; have eq : (mems 3839).erase 2=mems 3835 := by decide +kernel
      change Safe 4 ((mems 3839).erase (2 : V))
      rw [eq]; exact (fromGood g88)
    · intro _; have eq : (mems 3839).erase 3=mems 3831 := by decide +kernel
      change Safe 4 ((mems 3839).erase (3 : V))
      rw [eq]; exact (fromGood g107)
    · intro _; have eq : (mems 3839).erase 4=mems 3823 := by decide +kernel
      change Safe 4 ((mems 3839).erase (4 : V))
      rw [eq]; exact (fromGood g121)
    · intro _; have eq : (mems 3839).erase 5=mems 3807 := by decide +kernel
      change Safe 4 ((mems 3839).erase (5 : V))
      rw [eq]; exact (fromGood g142)
    · intro _; have eq : (mems 3839).erase 6=mems 3775 := by decide +kernel
      change Safe 4 ((mems 3839).erase (6 : V))
      rw [eq]; exact (fromGood g152)
    · intro _; have eq : (mems 3839).erase 7=mems 3711 := by decide +kernel
      change Safe 4 ((mems 3839).erase (7 : V))
      rw [eq]; exact (fromGood g162)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 3839).erase 9=mems 3327 := by decide +kernel
      change Safe 4 ((mems 3839).erase (9 : V))
      rw [eq]; exact (fromGood g171)
    · intro _; have eq : (mems 3839).erase 10=mems 2815 := by decide +kernel
      change Safe 4 ((mems 3839).erase (10 : V))
      rw [eq]; exact (fromGood g173)
    · intro _; have eq : (mems 3839).erase 11=mems 1791 := by decide +kernel
      change Safe 4 ((mems 3839).erase (11 : V))
      rw [eq]; exact (fromGood g175)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g177 : Good adj 4 (mems 2551) := by
  have datum : Data adj (mems 2551) (mems 1085440) (mems 0) (mems 4096) (fun i : V => if i.val=12 then mems 1107456 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2551).erase 1=mems 2549 := by decide +kernel
  exact .pivot _ _ _ _ _ 1 datum (by decide +kernel) (eq.symm ▸ g67)
theorem g178 : Good adj 4 (mems 2559) := by
  have datum : Data adj (mems 2559) (mems 155648) (mems 2) (mems 131072) (fun i : V => if i.val=17 then mems 353282 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2559).erase 3=mems 2551 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g177)
theorem g179 : Good adj 4 (mems 1533) := by
  have datum : Data adj (mems 1533) (mems 155648) (mems 0) (mems 8192) (fun i : V => if i.val=13 then mems 186880 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1533).erase 3=mems 1525 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g111)
theorem g180 : Good adj 4 (mems 1535) := by
  have datum : Data adj (mems 1535) (mems 1085440) (mems 8) (mems 1048576) (fun i : V => if i.val=20 then mems 186880 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1535).erase 1=mems 1533 := by decide +kernel
  exact .pivot _ _ _ _ _ 1 datum (by decide +kernel) (eq.symm ▸ g179)
theorem s181 : Safe 4 (mems 3583) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 3583) (mems 1241088) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 3583 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 1241088) (mems 3583) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 1241088).card+0 ≤ 41+(mems 0).card+(masks adj (mems 1241088) (mems 3583)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 3583).erase 0=mems 3582 := by decide +kernel
      change Safe 4 ((mems 3583).erase (0 : V))
      rw [eq]; exact (fromGood g31)
    · intro _; have eq : (mems 3583).erase 1=mems 3581 := by decide +kernel
      change Safe 4 ((mems 3583).erase (1 : V))
      rw [eq]; exact (fromGood g65)
    · intro _; have eq : (mems 3583).erase 2=mems 3579 := by decide +kernel
      change Safe 4 ((mems 3583).erase (2 : V))
      rw [eq]; exact (fromGood g90)
    · intro _; have eq : (mems 3583).erase 3=mems 3575 := by decide +kernel
      change Safe 4 ((mems 3583).erase (3 : V))
      rw [eq]; exact (fromGood g108)
    · intro _; have eq : (mems 3583).erase 4=mems 3567 := by decide +kernel
      change Safe 4 ((mems 3583).erase (4 : V))
      rw [eq]; exact (fromGood g125)
    · intro _; have eq : (mems 3583).erase 5=mems 3551 := by decide +kernel
      change Safe 4 ((mems 3583).erase (5 : V))
      rw [eq]; exact (fromGood g143)
    · intro _; have eq : (mems 3583).erase 6=mems 3519 := by decide +kernel
      change Safe 4 ((mems 3583).erase (6 : V))
      rw [eq]; exact (fromGood g156)
    · intro _; have eq : (mems 3583).erase 7=mems 3455 := by decide +kernel
      change Safe 4 ((mems 3583).erase (7 : V))
      rw [eq]; exact (fromGood g164)
    · intro _; have eq : (mems 3583).erase 8=mems 3327 := by decide +kernel
      change Safe 4 ((mems 3583).erase (8 : V))
      rw [eq]; exact (fromGood g171)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 3583).erase 10=mems 2559 := by decide +kernel
      change Safe 4 ((mems 3583).erase (10 : V))
      rw [eq]; exact (fromGood g178)
    · intro _; have eq : (mems 3583).erase 11=mems 1535 := by decide +kernel
      change Safe 4 ((mems 3583).erase (11 : V))
      rw [eq]; exact (fromGood g180)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g182 : Good adj 4 (mems 1023) := by
  have datum : Data adj (mems 1023) (mems 114688) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1023).erase 6=mems 959 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g157)
theorem s183 : Safe 4 (mems 3071) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 3071) (mems 1433600) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 3071 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 1433600) (mems 3071) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 1433600).card+0 ≤ 41+(mems 0).card+(masks adj (mems 1433600) (mems 3071)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 3071).erase 0=mems 3070 := by decide +kernel
      change Safe 4 ((mems 3071).erase (0 : V))
      rw [eq]; exact (fromGood g35)
    · intro _; have eq : (mems 3071).erase 1=mems 3069 := by decide +kernel
      change Safe 4 ((mems 3071).erase (1 : V))
      rw [eq]; exact (fromGood g69)
    · intro _; have eq : (mems 3071).erase 2=mems 3067 := by decide +kernel
      change Safe 4 ((mems 3071).erase (2 : V))
      rw [eq]; exact (fromGood g94)
    · intro _; have eq : (mems 3071).erase 3=mems 3063 := by decide +kernel
      change Safe 4 ((mems 3071).erase (3 : V))
      rw [eq]; exact (fromGood g109)
    · intro _; have eq : (mems 3071).erase 4=mems 3055 := by decide +kernel
      change Safe 4 ((mems 3071).erase (4 : V))
      rw [eq]; exact (fromGood g129)
    · intro _; have eq : (mems 3071).erase 5=mems 3039 := by decide +kernel
      change Safe 4 ((mems 3071).erase (5 : V))
      rw [eq]; exact (fromGood g144)
    · intro _; have eq : (mems 3071).erase 6=mems 3007 := by decide +kernel
      change Safe 4 ((mems 3071).erase (6 : V))
      rw [eq]; exact (fromGood g158)
    · intro _; have eq : (mems 3071).erase 7=mems 2943 := by decide +kernel
      change Safe 4 ((mems 3071).erase (7 : V))
      rw [eq]; exact (fromGood g166)
    · intro _; have eq : (mems 3071).erase 8=mems 2815 := by decide +kernel
      change Safe 4 ((mems 3071).erase (8 : V))
      rw [eq]; exact (fromGood g173)
    · intro _; have eq : (mems 3071).erase 9=mems 2559 := by decide +kernel
      change Safe 4 ((mems 3071).erase (9 : V))
      rw [eq]; exact (fromGood g178)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 3071).erase 11=mems 1023 := by decide +kernel
      change Safe 4 ((mems 3071).erase (11 : V))
      rw [eq]; exact (fromGood g182)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem s184 : Safe 4 (mems 2047) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 2047) (mems 774144) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 2047 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 774144) (mems 2047) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 774144).card+0 ≤ 41+(mems 0).card+(masks adj (mems 774144) (mems 2047)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 2047).erase 0=mems 2046 := by decide +kernel
      change Safe 4 ((mems 2047).erase (0 : V))
      rw [eq]; exact (fromGood g39)
    · intro _; have eq : (mems 2047).erase 1=mems 2045 := by decide +kernel
      change Safe 4 ((mems 2047).erase (1 : V))
      rw [eq]; exact (fromGood g73)
    · intro _; have eq : (mems 2047).erase 2=mems 2043 := by decide +kernel
      change Safe 4 ((mems 2047).erase (2 : V))
      rw [eq]; exact (fromGood g96)
    · intro _; have eq : (mems 2047).erase 3=mems 2039 := by decide +kernel
      change Safe 4 ((mems 2047).erase (3 : V))
      rw [eq]; exact (fromGood g113)
    · intro _; have eq : (mems 2047).erase 4=mems 2031 := by decide +kernel
      change Safe 4 ((mems 2047).erase (4 : V))
      rw [eq]; exact (fromGood g133)
    · intro _; have eq : (mems 2047).erase 5=mems 2015 := by decide +kernel
      change Safe 4 ((mems 2047).erase (5 : V))
      rw [eq]; exact (fromGood g148)
    · intro _; have eq : (mems 2047).erase 6=mems 1983 := by decide +kernel
      change Safe 4 ((mems 2047).erase (6 : V))
      rw [eq]; exact (fromGood g159)
    · intro _; have eq : (mems 2047).erase 7=mems 1919 := by decide +kernel
      change Safe 4 ((mems 2047).erase (7 : V))
      rw [eq]; exact (fromGood g168)
    · intro _; have eq : (mems 2047).erase 8=mems 1791 := by decide +kernel
      change Safe 4 ((mems 2047).erase (8 : V))
      rw [eq]; exact (fromGood g175)
    · intro _; have eq : (mems 2047).erase 9=mems 1535 := by decide +kernel
      change Safe 4 ((mems 2047).erase (9 : V))
      rw [eq]; exact (fromGood g180)
    · intro _; have eq : (mems 2047).erase 10=mems 1023 := by decide +kernel
      change Safe 4 ((mems 2047).erase (10 : V))
      rw [eq]; exact (fromGood g182)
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
theorem s185 : Safe 4 (mems 4095) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4095) (mems 503808) (mems 1) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4095 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 503808) (mems 4095) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 1).card+2*(mems 503808).card+0 ≤ 41+(mems 0).card+(masks adj (mems 503808) (mems 4095)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 4095).erase 0=mems 4094 := by decide +kernel
      change Safe 4 ((mems 4095).erase (0 : V))
      rw [eq]; exact s40
    · intro _; have eq : (mems 4095).erase 1=mems 4093 := by decide +kernel
      change Safe 4 ((mems 4095).erase (1 : V))
      rw [eq]; exact s74
    · intro _; have eq : (mems 4095).erase 2=mems 4091 := by decide +kernel
      change Safe 4 ((mems 4095).erase (2 : V))
      rw [eq]; exact s97
    · intro _; have eq : (mems 4095).erase 3=mems 4087 := by decide +kernel
      change Safe 4 ((mems 4095).erase (3 : V))
      rw [eq]; exact s114
    · intro _; have eq : (mems 4095).erase 4=mems 4079 := by decide +kernel
      change Safe 4 ((mems 4095).erase (4 : V))
      rw [eq]; exact s134
    · intro _; have eq : (mems 4095).erase 5=mems 4063 := by decide +kernel
      change Safe 4 ((mems 4095).erase (5 : V))
      rw [eq]; exact s149
    · intro _; have eq : (mems 4095).erase 6=mems 4031 := by decide +kernel
      change Safe 4 ((mems 4095).erase (6 : V))
      rw [eq]; exact s160
    · intro _; have eq : (mems 4095).erase 7=mems 3967 := by decide +kernel
      change Safe 4 ((mems 4095).erase (7 : V))
      rw [eq]; exact s169
    · intro _; have eq : (mems 4095).erase 8=mems 3839 := by decide +kernel
      change Safe 4 ((mems 4095).erase (8 : V))
      rw [eq]; exact s176
    · intro _; have eq : (mems 4095).erase 9=mems 3583 := by decide +kernel
      change Safe 4 ((mems 4095).erase (9 : V))
      rw [eq]; exact s181
    · intro _; have eq : (mems 4095).erase 10=mems 3071 := by decide +kernel
      change Safe 4 ((mems 4095).erase (10 : V))
      rw [eq]; exact s183
    · intro _; have eq : (mems 4095).erase 11=mems 2047 := by decide +kernel
      change Safe 4 ((mems 4095).erase (11 : V))
      rw [eq]; exact s184
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g186 : Good adj 4 (mems 7073) := by
  have datum : Data adj (mems 7073) (mems 786432) (mems 4224) (mems 786432) (fun i : V => if i.val=18 then mems 565392 else if i.val=19 then mems 287874 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g187 : Good adj 4 (mems 7137) := by
  have datum : Data adj (mems 7137) (mems 98304) (mems 6145) (mems 98304) (fun i : V => if i.val=15 then mems 204819 else if i.val=16 then mems 425989 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 7137).erase 6=mems 7073 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g186)
theorem g188 : Good adj 4 (mems 7145) := by
  have datum : Data adj (mems 7145) (mems 155648) (mems 4608) (mems 155648) (fun i : V => if i.val=13 then mems 933894 else if i.val=14 then mems 729106 else if i.val=17 then mems 353282 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 7145).erase 3=mems 7137 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g187)
theorem g189 : Good adj 4 (mems 10115) := by
  have datum : Data adj (mems 10115) (mems 655360) (mems 8194) (mems 655360) (fun i : V => if i.val=17 then mems 624664 else if i.val=19 then mems 215074 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g190 : Good adj 4 (mems 10179) := by
  have datum : Data adj (mems 10179) (mems 98304) (mems 9217) (mems 98304) (fun i : V => if i.val=15 then mems 202785 else if i.val=16 then mems 425989 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 10179).erase 6=mems 10115 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g189)
theorem g191 : Good adj 4 (mems 10195) := by
  have datum : Data adj (mems 10195) (mems 282624) (mems 8320) (mems 282624) (fun i : V => if i.val=12 then mems 835716 else if i.val=14 then mems 823432 else if i.val=18 then mems 219168 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 10195).erase 4=mems 10179 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g190)
theorem g192 : Good adj 4 (mems 13249) := by
  have datum : Data adj (mems 13249) (mems 65540) (mems 257) (mems 65540) (fun i : V => if i.val=2 then mems 68923 else if i.val=16 then mems 409638 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g193 : Good adj 4 (mems 19106) := by
  have datum : Data adj (mems 19106) (mems 1048576) (mems 16928) (mems 1048576) (fun i : V => if i.val=20 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g194 : Good adj 4 (mems 20130) := by
  have datum : Data adj (mems 20130) (mems 528384) (mems 18560) (mems 528384) (fun i : V => if i.val=12 then mems 559260 else if i.val=19 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 20130).erase 10=mems 19106 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 datum (by decide +kernel) (eq.symm ▸ g193)
theorem g195 : Good adj 4 (mems 20386) := by
  have datum : Data adj (mems 20386) (mems 163840) (mems 18944) (mems 163840) (fun i : V => if i.val=15 then mems 143937 else if i.val=17 then mems 104457 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 20386).erase 8=mems 20130 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g194)
theorem g196 : Good adj 4 (mems 20390) := by
  have datum : Data adj (mems 20390) (mems 77824) (mems 16640) (mems 77824) (fun i : V => if i.val=12 then mems 237585 else if i.val=13 then mems 364553 else if i.val=16 then mems 405569 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 20390).erase 2=mems 20386 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g195)
theorem g197 : Good adj 4 (mems 23456) := by
  have datum : Data adj (mems 23456) (mems 262160) (mems 160) (mems 262160) (fun i : V => if i.val=4 then mems 263407 else if i.val=18 then mems 107537 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g198 : Good adj 4 (mems 26498) := by
  have datum : Data adj (mems 26498) (mems 131080) (mems 514) (mems 131080) (fun i : V => if i.val=3 then mems 133751 else if i.val=17 then mems 104457 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g199 : Good adj 4 (mems 21376) := by
  have datum : Data adj (mems 21376) (mems 16) (mems 896) (mems 16) (fun i : V => if i.val=4 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g200 : Good adj 4 (mems 29568) := by
  have datum : Data adj (mems 29568) (mems 12) (mems 896) (mems 12) (fun i : V => if i.val=2 then mems 68923 else if i.val=3 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 29568).erase 13=mems 21376 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g199)
theorem g201 : Good adj 4 (mems 36497) := by
  have datum : Data adj (mems 36497) (mems 786432) (mems 32896) (mems 786432) (fun i : V => if i.val=18 then mems 537024 else if i.val=19 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g202 : Good adj 4 (mems 36505) := by
  have datum : Data adj (mems 36505) (mems 147456) (mems 35328) (mems 147456) (fun i : V => if i.val=14 then mems 661568 else if i.val=17 then mems 88352 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 36505).erase 3=mems 36497 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g201)
theorem g203 : Good adj 4 (mems 36509) := by
  have datum : Data adj (mems 36509) (mems 77824) (mems 32769) (mems 77824) (fun i : V => if i.val=12 then mems 466947 else if i.val=13 then mems 462881 else if i.val=16 then mems 405569 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 36509).erase 2=mems 36505 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g202)
theorem g204 : Good adj 4 (mems 39561) := by
  have datum : Data adj (mems 39561) (mems 1048578) (mems 520) (mems 1048578) (fun i : V => if i.val=1 then mems 1050492 else if i.val=20 then mems 91394 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g205 : Good adj 4 (mems 42641) := by
  have datum : Data adj (mems 42641) (mems 524320) (mems 144) (mems 524320) (fun i : V => if i.val=5 then mems 526814 else if i.val=19 then mems 88352 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g206 : Good adj 4 (mems 41601) := by
  have datum : Data adj (mems 41601) (mems 32) (mems 641) (mems 32) (fun i : V => if i.val=5 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g207 : Good adj 4 (mems 45697) := by
  have datum : Data adj (mems 45697) (mems 6) (mems 641) (mems 6) (fun i : V => if i.val=1 then mems 1050492 else if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 45697).erase 12=mems 41601 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g206)
theorem g208 : Good adj 4 (mems 52868) := by
  have datum : Data adj (mems 52868) (mems 65600) (mems 3072) (mems 65600) (fun i : V => if i.val=6 then mems 68923 else if i.val=16 then mems 397409 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g209 : Good adj 4 (mems 51840) := by
  have datum : Data adj (mems 51840) (mems 64) (mems 2688) (mems 64) (fun i : V => if i.val=6 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g210 : Good adj 4 (mems 55936) := by
  have datum : Data adj (mems 55936) (mems 18) (mems 2688) (mems 18) (fun i : V => if i.val=1 then mems 1050492 else if i.val=4 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 55936).erase 12=mems 51840 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g209)
theorem g211 : Good adj 4 (mems 50816) := by
  have datum : Data adj (mems 50816) (mems 64) (mems 1664) (mems 64) (fun i : V => if i.val=6 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g212 : Good adj 4 (mems 59008) := by
  have datum : Data adj (mems 59008) (mems 40) (mems 1664) (mems 40) (fun i : V => if i.val=3 then mems 133751 else if i.val=5 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 59008).erase 13=mems 50816 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g211)
theorem g213 : Good adj 4 (mems 57984) := by
  have datum : Data adj (mems 57984) (mems 8) (mems 33408) (mems 8) (fun i : V => if i.val=3 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g214 : Good adj 4 (mems 62080) := by
  have datum : Data adj (mems 62080) (mems 6) (mems 17024) (mems 6) (fun i : V => if i.val=1 then mems 1050492 else if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 62080).erase 12=mems 57984 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g213)
theorem g215 : Good adj 4 (mems 67851) := by
  have datum : Data adj (mems 67851) (mems 1048576) (mems 65800) (mems 1048576) (fun i : V => if i.val=20 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g216 : Good adj 4 (mems 68875) := by
  have datum : Data adj (mems 68875) (mems 135168) (mems 67585) (mems 135168) (fun i : V => if i.val=12 then mems 166421 else if i.val=17 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 68875).erase 10=mems 67851 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 datum (by decide +kernel) (eq.symm ▸ g215)
theorem g217 : Good adj 4 (mems 68907) := by
  have datum : Data adj (mems 68907) (mems 40960) (mems 66561) (mems 40960) (fun i : V => if i.val=13 then mems 312452 else if i.val=15 then mems 143937 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 68907).erase 5=mems 68875 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g216)
theorem g218 : Good adj 4 (mems 68923) := by
  have datum : Data adj (mems 68923) (mems 282624) (mems 65568) (mems 282624) (fun i : V => if i.val=12 then mems 835716 else if i.val=14 then mems 798912 else if i.val=18 then mems 62080 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 68923).erase 4=mems 68907 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g217)
theorem g219 : Good adj 4 (mems 71977) := by
  have datum : Data adj (mems 71977) (mems 8196) (mems 257) (mems 8196) (fun i : V => if i.val=2 then mems 10195 else if i.val=13 then mems 312452 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g220 : Good adj 4 (mems 75027) := by
  have datum : Data adj (mems 75027) (mems 4100) (mems 257) (mems 4100) (fun i : V => if i.val=2 then mems 7145 else if i.val=12 then mems 182788 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g221 : Good adj 4 (mems 78081) := by
  have datum : Data adj (mems 78081) (mems 4) (mems 257) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g222 : Good adj 4 (mems 85282) := by
  have datum : Data adj (mems 85282) (mems 32832) (mems 3072) (mems 32832) (fun i : V => if i.val=6 then mems 36509 else if i.val=15 then mems 143937 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g223 : Good adj 4 (mems 84256) := by
  have datum : Data adj (mems 84256) (mems 64) (mems 2336) (mems 64) (fun i : V => if i.val=6 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g224 : Good adj 4 (mems 88352) := by
  have datum : Data adj (mems 88352) (mems 20) (mems 2336) (mems 20) (fun i : V => if i.val=2 then mems 10195 else if i.val=4 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 88352).erase 12=mems 84256 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g223)
theorem g225 : Good adj 4 (mems 83202) := by
  have datum : Data adj (mems 83202) (mems 64) (mems 1282) (mems 64) (fun i : V => if i.val=6 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g226 : Good adj 4 (mems 91394) := by
  have datum : Data adj (mems 91394) (mems 12) (mems 1282) (mems 12) (fun i : V => if i.val=2 then mems 7145 else if i.val=3 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 91394).erase 13=mems 83202 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g225)
theorem g227 : Good adj 4 (mems 101401) := by
  have datum : Data adj (mems 101401) (mems 16448) (mems 3072) (mems 16448) (fun i : V => if i.val=6 then mems 20390 else if i.val=14 then mems 537024 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g228 : Good adj 4 (mems 100361) := by
  have datum : Data adj (mems 100361) (mems 64) (mems 2057) (mems 64) (fun i : V => if i.val=6 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g229 : Good adj 4 (mems 104457) := by
  have datum : Data adj (mems 104457) (mems 6) (mems 2057) (mems 6) (fun i : V => if i.val=1 then mems 1050492 else if i.val=2 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 104457).erase 12=mems 100361 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g228)
theorem g230 : Good adj 4 (mems 99345) := by
  have datum : Data adj (mems 99345) (mems 64) (mems 1041) (mems 64) (fun i : V => if i.val=6 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g231 : Good adj 4 (mems 107537) := by
  have datum : Data adj (mems 107537) (mems 36) (mems 1041) (mems 36) (fun i : V => if i.val=2 then mems 7145 else if i.val=5 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 107537).erase 13=mems 99345 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g230)
theorem g232 : Good adj 4 (mems 117760) := by
  have datum : Data adj (mems 117760) (mems 64) (mems 3072) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g233 : Good adj 4 (mems 133683) := by
  have datum : Data adj (mems 133683) (mems 786432) (mems 131074) (mems 786432) (fun i : V => if i.val=18 then mems 537024 else if i.val=19 then mems 287874 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g234 : Good adj 4 (mems 133747) := by
  have datum : Data adj (mems 133747) (mems 49152) (mems 133632) (mems 49152) (fun i : V => if i.val=14 then mems 563336 else if i.val=15 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 133747).erase 6=mems 133683 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g233)
theorem g235 : Good adj 4 (mems 133751) := by
  have datum : Data adj (mems 133751) (mems 77824) (mems 131073) (mems 77824) (fun i : V => if i.val=12 then mems 369665 else if i.val=13 then mems 364553 else if i.val=16 then mems 307329 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 133751).erase 2=mems 133747 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g234)
theorem g236 : Good adj 4 (mems 137825) := by
  have datum : Data adj (mems 137825) (mems 525312) (mems 2112) (mems 525312) (fun i : V => if i.val=10 then mems 526814 else if i.val=19 then mems 91394 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g237 : Good adj 4 (mems 139859) := by
  have datum : Data adj (mems 139859) (mems 16392) (mems 514) (mems 16392) (fun i : V => if i.val=3 then mems 20390 else if i.val=14 then mems 563336 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g238 : Good adj 4 (mems 135745) := by
  have datum : Data adj (mems 135745) (mems 1024) (mems 577) (mems 1024) (fun i : V => if i.val=10 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g239 : Good adj 4 (mems 143937) := by
  have datum : Data adj (mems 143937) (mems 12) (mems 577) (mems 12) (fun i : V => if i.val=2 then mems 68923 else if i.val=3 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 143937).erase 13=mems 135745 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g238)
theorem g240 : Good adj 4 (mems 150054) := by
  have datum : Data adj (mems 150054) (mems 8200) (mems 514) (mems 8200) (fun i : V => if i.val=3 then mems 10195 else if i.val=13 then mems 299145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g241 : Good adj 4 (mems 137760) := by
  have datum : Data adj (mems 137760) (mems 1024) (mems 2592) (mems 1024) (fun i : V => if i.val=10 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g242 : Good adj 4 (mems 154144) := by
  have datum : Data adj (mems 154144) (mems 24) (mems 2592) (mems 24) (fun i : V => if i.val=3 then mems 10195 else if i.val=4 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 154144).erase 14=mems 137760 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g241)
theorem g243 : Good adj 4 (mems 156162) := by
  have datum : Data adj (mems 156162) (mems 8) (mems 514) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g244 : Good adj 4 (mems 166421) := by
  have datum : Data adj (mems 166421) (mems 262400) (mems 5) (mems 262400) (fun i : V => if i.val=8 then mems 263407 else if i.val=18 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g245 : Good adj 4 (mems 137729) := by
  have datum : Data adj (mems 137729) (mems 1024) (mems 2561) (mems 1024) (fun i : V => if i.val=10 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g246 : Good adj 4 (mems 170497) := by
  have datum : Data adj (mems 170497) (mems 258) (mems 2561) (mems 258) (fun i : V => if i.val=1 then mems 1050492 else if i.val=8 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 170497).erase 15=mems 137729 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g245)
theorem g247 : Good adj 4 (mems 164369) := by
  have datum : Data adj (mems 164369) (mems 256) (mems 529) (mems 256) (fun i : V => if i.val=8 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g248 : Good adj 4 (mems 172561) := by
  have datum : Data adj (mems 172561) (mems 40) (mems 529) (mems 40) (fun i : V => if i.val=3 then mems 20390 else if i.val=5 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 172561).erase 13=mems 164369 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g247)
theorem g249 : Good adj 4 (mems 172545) := by
  have datum : Data adj (mems 172545) (mems 8) (mems 33281) (mems 8) (fun i : V => if i.val=3 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g250 : Good adj 4 (mems 176641) := by
  have datum : Data adj (mems 176641) (mems 6) (mems 131585) (mems 6) (fun i : V => if i.val=1 then mems 1050492 else if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 176641).erase 12=mems 172545 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g249)
theorem g251 : Good adj 4 (mems 166404) := by
  have datum : Data adj (mems 166404) (mems 256) (mems 2564) (mems 256) (fun i : V => if i.val=8 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g252 : Good adj 4 (mems 182788) := by
  have datum : Data adj (mems 182788) (mems 72) (mems 2564) (mems 72) (fun i : V => if i.val=3 then mems 10195 else if i.val=6 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 182788).erase 14=mems 166404 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g251)
theorem g253 : Good adj 4 (mems 186880) := by
  have datum : Data adj (mems 186880) (mems 10) (mems 2560) (mems 10) (fun i : V => if i.val=1 then mems 1050492 else if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g254 : Good adj 4 (mems 198707) := by
  have datum : Data adj (mems 198707) (mems 1048704) (mems 48) (mems 1048704) (fun i : V => if i.val=7 then mems 1050492 else if i.val=20 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g255 : Good adj 4 (mems 137249) := by
  have datum : Data adj (mems 137249) (mems 1024) (mems 2081) (mems 1024) (fun i : V => if i.val=10 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g256 : Good adj 4 (mems 202785) := by
  have datum : Data adj (mems 202785) (mems 132) (mems 2081) (mems 132) (fun i : V => if i.val=2 then mems 10195 else if i.val=7 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 202785).erase 16=mems 137249 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 datum (by decide +kernel) (eq.symm ▸ g255)
theorem g257 : Good adj 4 (mems 196627) := by
  have datum : Data adj (mems 196627) (mems 128) (mems 19) (mems 128) (fun i : V => if i.val=7 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g258 : Good adj 4 (mems 204819) := by
  have datum : Data adj (mems 204819) (mems 12) (mems 19) (mems 12) (fun i : V => if i.val=2 then mems 7145 else if i.val=3 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 204819).erase 13=mems 196627 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g257)
theorem g259 : Good adj 4 (mems 198690) := by
  have datum : Data adj (mems 198690) (mems 128) (mems 2082) (mems 128) (fun i : V => if i.val=7 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g260 : Good adj 4 (mems 215074) := by
  have datum : Data adj (mems 215074) (mems 72) (mems 2082) (mems 72) (fun i : V => if i.val=3 then mems 10195 else if i.val=6 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 215074).erase 14=mems 198690 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g259)
theorem g261 : Good adj 4 (mems 215072) := by
  have datum : Data adj (mems 215072) (mems 8) (mems 67616) (mems 8) (fun i : V => if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g262 : Good adj 4 (mems 219168) := by
  have datum : Data adj (mems 219168) (mems 20) (mems 133152) (mems 20) (fun i : V => if i.val=2 then mems 10195 else if i.val=4 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 219168).erase 12=mems 215072 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g261)
theorem g263 : Good adj 4 (mems 165905) := by
  have datum : Data adj (mems 165905) (mems 256) (mems 2065) (mems 256) (fun i : V => if i.val=8 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g264 : Good adj 4 (mems 231441) := by
  have datum : Data adj (mems 231441) (mems 192) (mems 2065) (mems 192) (fun i : V => if i.val=6 then mems 20390 else if i.val=7 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 231441).erase 16=mems 165905 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 datum (by decide +kernel) (eq.symm ▸ g263)
theorem g265 : Good adj 4 (mems 231425) := by
  have datum : Data adj (mems 231425) (mems 64) (mems 133121) (mems 64) (fun i : V => if i.val=6 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g266 : Good adj 4 (mems 235521) := by
  have datum : Data adj (mems 235521) (mems 6) (mems 133121) (mems 6) (fun i : V => if i.val=1 then mems 1050492 else if i.val=2 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 235521).erase 12=mems 231425 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g265)
theorem g267 : Good adj 4 (mems 229393) := by
  have datum : Data adj (mems 229393) (mems 64) (mems 131089) (mems 64) (fun i : V => if i.val=6 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g268 : Good adj 4 (mems 237585) := by
  have datum : Data adj (mems 237585) (mems 12) (mems 32785) (mems 12) (fun i : V => if i.val=2 then mems 7145 else if i.val=3 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 237585).erase 13=mems 229393 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g267)
theorem g269 : Good adj 4 (mems 263339) := by
  have datum : Data adj (mems 263339) (mems 655360) (mems 262146) (mems 655360) (fun i : V => if i.val=17 then mems 598290 else if i.val=19 then mems 156162 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g270 : Good adj 4 (mems 263403) := by
  have datum : Data adj (mems 263403) (mems 49152) (mems 263296) (mems 49152) (fun i : V => if i.val=14 then mems 565392 else if i.val=15 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 263403).erase 6=mems 263339 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g269)
theorem g271 : Good adj 4 (mems 263407) := by
  have datum : Data adj (mems 263407) (mems 77824) (mems 262145) (mems 77824) (fun i : V => if i.val=12 then mems 237585 else if i.val=13 then mems 235521 else if i.val=16 then mems 176641 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 263407).erase 2=mems 263403 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g270)
theorem g272 : Good adj 4 (mems 266473) := by
  have datum : Data adj (mems 266473) (mems 16400) (mems 160) (mems 16400) (fun i : V => if i.val=4 then mems 20390 else if i.val=14 then mems 565392 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g273 : Good adj 4 (mems 271555) := by
  have datum : Data adj (mems 271555) (mems 1050624) (mems 1088) (mems 1050624) (fun i : V => if i.val=11 then mems 1050492 else if i.val=20 then mems 88352 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g274 : Good adj 4 (mems 270529) := by
  have datum : Data adj (mems 270529) (mems 2048) (mems 193) (mems 2048) (fun i : V => if i.val=11 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g275 : Good adj 4 (mems 274625) := by
  have datum : Data adj (mems 274625) (mems 20) (mems 193) (mems 20) (fun i : V => if i.val=2 then mems 68923 else if i.val=4 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 274625).erase 12=mems 270529 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g274)
theorem g276 : Good adj 4 (mems 279718) := by
  have datum : Data adj (mems 279718) (mems 4112) (mems 160) (mems 4112) (fun i : V => if i.val=4 then mems 7145 else if i.val=12 then mems 172561 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g277 : Good adj 4 (mems 282784) := by
  have datum : Data adj (mems 282784) (mems 16) (mems 160) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g278 : Good adj 4 (mems 271490) := by
  have datum : Data adj (mems 271490) (mems 2048) (mems 1154) (mems 2048) (fun i : V => if i.val=11 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g279 : Good adj 4 (mems 287874) := by
  have datum : Data adj (mems 287874) (mems 24) (mems 1154) (mems 24) (fun i : V => if i.val=3 then mems 133751 else if i.val=4 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 287874).erase 14=mems 271490 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g278)
theorem g280 : Good adj 4 (mems 296077) := by
  have datum : Data adj (mems 296077) (mems 131328) (mems 5) (mems 131328) (fun i : V => if i.val=8 then mems 133751 else if i.val=17 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g281 : Good adj 4 (mems 295049) := by
  have datum : Data adj (mems 295049) (mems 256) (mems 137) (mems 256) (fun i : V => if i.val=8 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g282 : Good adj 4 (mems 299145) := by
  have datum : Data adj (mems 299145) (mems 18) (mems 137) (mems 18) (fun i : V => if i.val=1 then mems 1050492 else if i.val=4 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 299145).erase 12=mems 295049 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g281)
theorem g283 : Good adj 4 (mems 271489) := by
  have datum : Data adj (mems 271489) (mems 2048) (mems 1153) (mems 2048) (fun i : V => if i.val=11 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g284 : Good adj 4 (mems 304257) := by
  have datum : Data adj (mems 304257) (mems 288) (mems 1153) (mems 288) (fun i : V => if i.val=5 then mems 526814 else if i.val=8 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 304257).erase 15=mems 271489 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g283)
theorem g285 : Good adj 4 (mems 303233) := by
  have datum : Data adj (mems 303233) (mems 32) (mems 262273) (mems 32) (fun i : V => if i.val=5 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g286 : Good adj 4 (mems 307329) := by
  have datum : Data adj (mems 307329) (mems 6) (mems 262273) (mems 6) (fun i : V => if i.val=1 then mems 1050492 else if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 307329).erase 12=mems 303233 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g285)
theorem g287 : Good adj 4 (mems 296068) := by
  have datum : Data adj (mems 296068) (mems 256) (mems 1156) (mems 256) (fun i : V => if i.val=8 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g288 : Good adj 4 (mems 312452) := by
  have datum : Data adj (mems 312452) (mems 80) (mems 1156) (mems 80) (fun i : V => if i.val=4 then mems 7145 else if i.val=6 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 312452).erase 14=mems 296068 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g287)
theorem g289 : Good adj 4 (mems 304256) := by
  have datum : Data adj (mems 304256) (mems 32) (mems 263296) (mems 32) (fun i : V => if i.val=5 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g290 : Good adj 4 (mems 320640) := by
  have datum : Data adj (mems 320640) (mems 24) (mems 33920) (mems 24) (fun i : V => if i.val=3 then mems 133751 else if i.val=4 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 320640).erase 14=mems 304256 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g289)
theorem g291 : Good adj 4 (mems 328747) := by
  have datum : Data adj (mems 328747) (mems 524800) (mems 10) (mems 524800) (fun i : V => if i.val=9 then mems 526814 else if i.val=19 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g292 : Good adj 4 (mems 327721) := by
  have datum : Data adj (mems 327721) (mems 512) (mems 41) (mems 512) (fun i : V => if i.val=9 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g293 : Good adj 4 (mems 331817) := by
  have datum : Data adj (mems 331817) (mems 20) (mems 41) (mems 20) (fun i : V => if i.val=2 then mems 10195 else if i.val=4 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 331817).erase 12=mems 327721 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g292)
theorem g294 : Good adj 4 (mems 271363) := by
  have datum : Data adj (mems 271363) (mems 2048) (mems 1027) (mems 2048) (fun i : V => if i.val=11 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g295 : Good adj 4 (mems 336899) := by
  have datum : Data adj (mems 336899) (mems 516) (mems 1027) (mems 516) (fun i : V => if i.val=2 then mems 7145 else if i.val=9 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 336899).erase 16=mems 271363 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 datum (by decide +kernel) (eq.symm ▸ g294)
theorem g296 : Good adj 4 (mems 328738) := by
  have datum : Data adj (mems 328738) (mems 512) (mems 1058) (mems 512) (fun i : V => if i.val=9 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g297 : Good adj 4 (mems 345122) := by
  have datum : Data adj (mems 345122) (mems 80) (mems 1058) (mems 80) (fun i : V => if i.val=4 then mems 7145 else if i.val=6 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 345122).erase 14=mems 328738 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g296)
theorem g298 : Good adj 4 (mems 345090) := by
  have datum : Data adj (mems 345090) (mems 16) (mems 66562) (mems 16) (fun i : V => if i.val=4 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g299 : Good adj 4 (mems 353282) := by
  have datum : Data adj (mems 353282) (mems 12) (mems 263170) (mems 12) (fun i : V => if i.val=2 then mems 7145 else if i.val=3 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 353282).erase 13=mems 345090 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g298)
theorem g300 : Good adj 4 (mems 328713) := by
  have datum : Data adj (mems 328713) (mems 512) (mems 1033) (mems 512) (fun i : V => if i.val=9 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g301 : Good adj 4 (mems 361481) := by
  have datum : Data adj (mems 361481) (mems 320) (mems 1033) (mems 320) (fun i : V => if i.val=6 then mems 20390 else if i.val=8 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 361481).erase 15=mems 328713 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g300)
theorem g302 : Good adj 4 (mems 360457) := by
  have datum : Data adj (mems 360457) (mems 64) (mems 262153) (mems 64) (fun i : V => if i.val=6 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g303 : Good adj 4 (mems 364553) := by
  have datum : Data adj (mems 364553) (mems 6) (mems 262153) (mems 6) (fun i : V => if i.val=1 then mems 1050492 else if i.val=2 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 364553).erase 12=mems 360457 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g302)
theorem g304 : Good adj 4 (mems 361473) := by
  have datum : Data adj (mems 361473) (mems 64) (mems 263169) (mems 64) (fun i : V => if i.val=6 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g305 : Good adj 4 (mems 369665) := by
  have datum : Data adj (mems 369665) (mems 36) (mems 263169) (mems 36) (fun i : V => if i.val=2 then mems 7145 else if i.val=5 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 369665).erase 13=mems 361473 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g304)
theorem g306 : Good adj 4 (mems 393319) := by
  have datum : Data adj (mems 393319) (mems 33024) (mems 5) (mems 33024) (fun i : V => if i.val=8 then mems 36509 else if i.val=15 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g307 : Good adj 4 (mems 135265) := by
  have datum : Data adj (mems 135265) (mems 1024) (mems 97) (mems 1024) (fun i : V => if i.val=10 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g308 : Good adj 4 (mems 397409) := by
  have datum : Data adj (mems 397409) (mems 272) (mems 97) (mems 272) (fun i : V => if i.val=4 then mems 20390 else if i.val=8 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 397409).erase 18=mems 135265 := by decide +kernel
  exact .pivot _ _ _ _ _ 18 datum (by decide +kernel) (eq.symm ▸ g307)
theorem g309 : Good adj 4 (mems 270403) := by
  have datum : Data adj (mems 270403) (mems 2048) (mems 67) (mems 2048) (fun i : V => if i.val=11 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g310 : Good adj 4 (mems 401475) := by
  have datum : Data adj (mems 401475) (mems 264) (mems 67) (mems 264) (fun i : V => if i.val=3 then mems 20390 else if i.val=8 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 401475).erase 17=mems 270403 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 datum (by decide +kernel) (eq.symm ▸ g309)
theorem g311 : Good adj 4 (mems 397377) := by
  have datum : Data adj (mems 397377) (mems 16) (mems 131137) (mems 16) (fun i : V => if i.val=4 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g312 : Good adj 4 (mems 405569) := by
  have datum : Data adj (mems 405569) (mems 12) (mems 262209) (mems 12) (fun i : V => if i.val=2 then mems 68923 else if i.val=3 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 405569).erase 13=mems 397377 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g311)
theorem g313 : Good adj 4 (mems 393254) := by
  have datum : Data adj (mems 393254) (mems 256) (mems 38) (mems 256) (fun i : V => if i.val=8 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g314 : Good adj 4 (mems 409638) := by
  have datum : Data adj (mems 409638) (mems 24) (mems 38) (mems 24) (fun i : V => if i.val=3 then mems 10195 else if i.val=4 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 409638).erase 14=mems 393254 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g313)
theorem g315 : Good adj 4 (mems 425989) := by
  have datum : Data adj (mems 425989) (mems 256) (mems 5) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g316 : Good adj 4 (mems 327715) := by
  have datum : Data adj (mems 327715) (mems 512) (mems 35) (mems 512) (fun i : V => if i.val=9 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g317 : Good adj 4 (mems 458787) := by
  have datum : Data adj (mems 458787) (mems 384) (mems 35) (mems 384) (fun i : V => if i.val=7 then mems 1050492 else if i.val=8 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 458787).erase 17=mems 327715 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 datum (by decide +kernel) (eq.symm ▸ g316)
theorem g318 : Good adj 4 (mems 458785) := by
  have datum : Data adj (mems 458785) (mems 128) (mems 262177) (mems 128) (fun i : V => if i.val=7 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g319 : Good adj 4 (mems 462881) := by
  have datum : Data adj (mems 462881) (mems 20) (mems 131105) (mems 20) (fun i : V => if i.val=2 then mems 10195 else if i.val=4 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 462881).erase 12=mems 458785 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g318)
theorem g320 : Good adj 4 (mems 458755) := by
  have datum : Data adj (mems 458755) (mems 128) (mems 262147) (mems 128) (fun i : V => if i.val=7 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g321 : Good adj 4 (mems 466947) := by
  have datum : Data adj (mems 466947) (mems 12) (mems 262147) (mems 12) (fun i : V => if i.val=2 then mems 7145 else if i.val=3 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 466947).erase 13=mems 458755 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g320)
theorem g322 : Good adj 4 (mems 458786) := by
  have datum : Data adj (mems 458786) (mems 128) (mems 262178) (mems 128) (fun i : V => if i.val=7 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g323 : Good adj 4 (mems 475170) := by
  have datum : Data adj (mems 475170) (mems 24) (mems 65570) (mems 24) (fun i : V => if i.val=3 then mems 10195 else if i.val=4 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 475170).erase 14=mems 458786 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g322)
theorem g324 : Good adj 4 (mems 499713) := by
  have datum : Data adj (mems 499713) (mems 260) (mems 1) (mems 4) (fun i : V => if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g325 : Good adj 4 (mems 503809) := by
  have datum : Data adj (mems 503809) (mems 22) (mems 131073) (mems 18) (fun i : V => if i.val=1 then mems 1050492 else if i.val=4 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 503809).erase 12=mems 499713 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g324)
theorem g326 : Good adj 4 (mems 526746) := by
  have datum : Data adj (mems 526746) (mems 393216) (mems 524290) (mems 393216) (fun i : V => if i.val=17 then mems 336899 else if i.val=18 then mems 143937 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g327 : Good adj 4 (mems 526810) := by
  have datum : Data adj (mems 526810) (mems 49152) (mems 526464) (mems 49152) (fun i : V => if i.val=14 then mems 45697 else if i.val=15 then mems 154144 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 526810).erase 6=mems 526746 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g326)
theorem g328 : Good adj 4 (mems 526814) := by
  have datum : Data adj (mems 526814) (mems 77824) (mems 524544) (mems 77824) (fun i : V => if i.val=12 then mems 369665 else if i.val=13 then mems 462881 else if i.val=16 then mems 176641 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 526814).erase 2=mems 526810 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g327)
theorem g329 : Good adj 4 (mems 530888) := by
  have datum : Data adj (mems 530888) (mems 132096) (mems 2112) (mems 132096) (fun i : V => if i.val=10 then mems 133751 else if i.val=17 then mems 107537 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g330 : Good adj 4 (mems 532946) := by
  have datum : Data adj (mems 532946) (mems 32800) (mems 144) (mems 32800) (fun i : V => if i.val=5 then mems 36509 else if i.val=15 then mems 154144 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g331 : Good adj 4 (mems 528832) := by
  have datum : Data adj (mems 528832) (mems 1024) (mems 448) (mems 1024) (fun i : V => if i.val=10 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g332 : Good adj 4 (mems 537024) := by
  have datum : Data adj (mems 537024) (mems 36) (mems 448) (mems 36) (fun i : V => if i.val=2 then mems 68923 else if i.val=5 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 537024).erase 13=mems 528832 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g331)
theorem g333 : Good adj 4 (mems 543110) := by
  have datum : Data adj (mems 543110) (mems 1048577) (mems 260) (mems 1048577) (fun i : V => if i.val=0 then mems 1050492 else if i.val=20 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g334 : Good adj 4 (mems 530816) := by
  have datum : Data adj (mems 530816) (mems 1024) (mems 2432) (mems 1024) (fun i : V => if i.val=10 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g335 : Good adj 4 (mems 547200) := by
  have datum : Data adj (mems 547200) (mems 17) (mems 2432) (mems 17) (fun i : V => if i.val=0 then mems 1050492 else if i.val=4 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 547200).erase 14=mems 530816 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g334)
theorem g336 : Good adj 4 (mems 532866) := by
  have datum : Data adj (mems 532866) (mems 32) (mems 386) (mems 32) (fun i : V => if i.val=5 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g337 : Good adj 4 (mems 549250) := by
  have datum : Data adj (mems 549250) (mems 9) (mems 386) (mems 9) (fun i : V => if i.val=0 then mems 1050492 else if i.val=3 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 549250).erase 14=mems 532866 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g336)
theorem g338 : Good adj 4 (mems 553344) := by
  have datum : Data adj (mems 553344) (mems 5) (mems 384) (mems 5) (fun i : V => if i.val=0 then mems 1050492 else if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g339 : Good adj 4 (mems 559260) := by
  have datum : Data adj (mems 559260) (mems 8224) (mems 144) (mems 8224) (fun i : V => if i.val=5 then mems 10195 else if i.val=13 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g340 : Good adj 4 (mems 530568) := by
  have datum : Data adj (mems 530568) (mems 1024) (mems 2184) (mems 1024) (fun i : V => if i.val=10 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g341 : Good adj 4 (mems 563336) := by
  have datum : Data adj (mems 563336) (mems 34) (mems 2184) (mems 34) (fun i : V => if i.val=1 then mems 1050492 else if i.val=5 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 563336).erase 15=mems 530568 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g340)
theorem g342 : Good adj 4 (mems 565392) := by
  have datum : Data adj (mems 565392) (mems 32) (mems 144) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g343 : Good adj 4 (mems 51332) := by
  have datum : Data adj (mems 51332) (mems 64) (mems 2180) (mems 64) (fun i : V => if i.val=6 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g344 : Good adj 4 (mems 575620) := by
  have datum : Data adj (mems 575620) (mems 33) (mems 2180) (mems 33) (fun i : V => if i.val=0 then mems 1050492 else if i.val=5 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 575620).erase 19=mems 51332 := by decide +kernel
  exact .pivot _ _ _ _ _ 19 datum (by decide +kernel) (eq.symm ▸ g343)
theorem g345 : Good adj 4 (mems 563328) := by
  have datum : Data adj (mems 563328) (mems 2) (mems 526464) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g346 : Good adj 4 (mems 579712) := by
  have datum : Data adj (mems 579712) (mems 17) (mems 34944) (mems 17) (fun i : V => if i.val=0 then mems 1050492 else if i.val=4 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 579712).erase 14=mems 563328 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g345)
theorem g347 : Good adj 4 (mems 592154) := by
  have datum : Data adj (mems 592154) (mems 262656) (mems 10) (mems 262656) (fun i : V => if i.val=9 then mems 263407 else if i.val=18 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g348 : Good adj 4 (mems 530696) := by
  have datum : Data adj (mems 530696) (mems 1024) (mems 2312) (mems 1024) (fun i : V => if i.val=10 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g349 : Good adj 4 (mems 596232) := by
  have datum : Data adj (mems 596232) (mems 516) (mems 2312) (mems 516) (fun i : V => if i.val=2 then mems 10195 else if i.val=9 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 596232).erase 16=mems 530696 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 datum (by decide +kernel) (eq.symm ▸ g348)
theorem g350 : Good adj 4 (mems 590098) := by
  have datum : Data adj (mems 590098) (mems 512) (mems 274) (mems 512) (fun i : V => if i.val=9 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g351 : Good adj 4 (mems 598290) := by
  have datum : Data adj (mems 598290) (mems 36) (mems 274) (mems 36) (fun i : V => if i.val=2 then mems 7145 else if i.val=5 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 598290).erase 13=mems 590098 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g350)
theorem g352 : Good adj 4 (mems 592130) := by
  have datum : Data adj (mems 592130) (mems 512) (mems 2306) (mems 512) (fun i : V => if i.val=9 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g353 : Good adj 4 (mems 608514) := by
  have datum : Data adj (mems 608514) (mems 65) (mems 2306) (mems 65) (fun i : V => if i.val=0 then mems 1050492 else if i.val=6 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 608514).erase 14=mems 592130 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g352)
theorem g354 : Good adj 4 (mems 612608) := by
  have datum : Data adj (mems 612608) (mems 5) (mems 2304) (mems 5) (fun i : V => if i.val=0 then mems 1050492 else if i.val=2 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g355 : Good adj 4 (mems 614658) := by
  have datum : Data adj (mems 614658) (mems 5) (mems 258) (mems 5) (fun i : V => if i.val=0 then mems 1050492 else if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g356 : Good adj 4 (mems 591896) := by
  have datum : Data adj (mems 591896) (mems 512) (mems 2072) (mems 512) (fun i : V => if i.val=9 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g357 : Good adj 4 (mems 624664) := by
  have datum : Data adj (mems 624664) (mems 96) (mems 2072) (mems 96) (fun i : V => if i.val=5 then mems 10195 else if i.val=6 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 624664).erase 15=mems 591896 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g356)
theorem g358 : Good adj 4 (mems 624648) := by
  have datum : Data adj (mems 624648) (mems 32) (mems 67592) (mems 32) (fun i : V => if i.val=5 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g359 : Good adj 4 (mems 628744) := by
  have datum : Data adj (mems 628744) (mems 6) (mems 526344) (mems 6) (fun i : V => if i.val=1 then mems 1050492 else if i.val=2 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 628744).erase 12=mems 624648 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g358)
theorem g360 : Good adj 4 (mems 657494) := by
  have datum : Data adj (mems 657494) (mems 5120) (mems 2112) (mems 5120) (fun i : V => if i.val=10 then mems 7145 else if i.val=12 then mems 59008 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g361 : Good adj 4 (mems 661568) := by
  have datum : Data adj (mems 661568) (mems 1024) (mems 2112) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g362 : Good adj 4 (mems 655442) := by
  have datum : Data adj (mems 655442) (mems 1024) (mems 82) (mems 1024) (fun i : V => if i.val=10 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g363 : Good adj 4 (mems 663634) := by
  have datum : Data adj (mems 663634) (mems 40) (mems 82) (mems 40) (fun i : V => if i.val=3 then mems 20390 else if i.val=5 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 663634).erase 13=mems 655442 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g362)
theorem g364 : Good adj 4 (mems 657414) := by
  have datum : Data adj (mems 657414) (mems 1024) (mems 2054) (mems 1024) (fun i : V => if i.val=10 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g365 : Good adj 4 (mems 673798) := by
  have datum : Data adj (mems 673798) (mems 9) (mems 2054) (mems 9) (fun i : V => if i.val=0 then mems 1050492 else if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 673798).erase 14=mems 657414 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g364)
theorem g366 : Good adj 4 (mems 657428) := by
  have datum : Data adj (mems 657428) (mems 1024) (mems 2068) (mems 1024) (fun i : V => if i.val=10 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g367 : Good adj 4 (mems 690196) := by
  have datum : Data adj (mems 690196) (mems 288) (mems 2068) (mems 288) (fun i : V => if i.val=5 then mems 10195 else if i.val=8 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 690196).erase 15=mems 657428 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g366)
theorem g368 : Good adj 4 (mems 690180) := by
  have datum : Data adj (mems 690180) (mems 32) (mems 133124) (mems 32) (fun i : V => if i.val=5 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g369 : Good adj 4 (mems 706564) := by
  have datum : Data adj (mems 706564) (mems 9) (mems 34820) (mems 9) (fun i : V => if i.val=0 then mems 1050492 else if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 706564).erase 14=mems 690180 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g368)
theorem g370 : Good adj 4 (mems 657426) := by
  have datum : Data adj (mems 657426) (mems 1024) (mems 2066) (mems 1024) (fun i : V => if i.val=10 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g371 : Good adj 4 (mems 722962) := by
  have datum : Data adj (mems 722962) (mems 640) (mems 2066) (mems 640) (fun i : V => if i.val=7 then mems 1050492 else if i.val=9 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 722962).erase 16=mems 657426 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 datum (by decide +kernel) (eq.symm ▸ g370)
theorem g372 : Good adj 4 (mems 720914) := by
  have datum : Data adj (mems 720914) (mems 128) (mems 524306) (mems 128) (fun i : V => if i.val=7 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g373 : Good adj 4 (mems 729106) := by
  have datum : Data adj (mems 729106) (mems 12) (mems 524306) (mems 12) (fun i : V => if i.val=2 then mems 7145 else if i.val=3 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 729106).erase 13=mems 720914 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g372)
theorem g374 : Good adj 4 (mems 722946) := by
  have datum : Data adj (mems 722946) (mems 128) (mems 526338) (mems 128) (fun i : V => if i.val=7 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g375 : Good adj 4 (mems 739330) := by
  have datum : Data adj (mems 739330) (mems 9) (mems 67586) (mems 9) (fun i : V => if i.val=0 then mems 1050492 else if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 739330).erase 14=mems 722946 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g374)
theorem g376 : Good adj 4 (mems 722960) := by
  have datum : Data adj (mems 722960) (mems 128) (mems 526352) (mems 128) (fun i : V => if i.val=7 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g377 : Good adj 4 (mems 755728) := by
  have datum : Data adj (mems 755728) (mems 96) (mems 133136) (mems 96) (fun i : V => if i.val=5 then mems 10195 else if i.val=6 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 755728).erase 15=mems 722960 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g376)
theorem g378 : Good adj 4 (mems 755712) := by
  have datum : Data adj (mems 755712) (mems 32) (mems 198656) (mems 32) (fun i : V => if i.val=5 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g379 : Good adj 4 (mems 759808) := by
  have datum : Data adj (mems 759808) (mems 1026) (mems 67584) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 759808).erase 12=mems 755712 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g378)
theorem g380 : Good adj 4 (mems 776192) := by
  have datum : Data adj (mems 776192) (mems 73) (mems 6144) (mems 9) (fun i : V => if i.val=0 then mems 1050492 else if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 776192).erase 14=mems 759808 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g379)
theorem g381 : Good adj 4 (mems 786638) := by
  have datum : Data adj (mems 786638) (mems 66048) (mems 10) (mems 66048) (fun i : V => if i.val=9 then mems 68923 else if i.val=16 then mems 154144 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g382 : Good adj 4 (mems 528584) := by
  have datum : Data adj (mems 528584) (mems 1024) (mems 200) (mems 1024) (fun i : V => if i.val=10 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g383 : Good adj 4 (mems 790728) := by
  have datum : Data adj (mems 790728) (mems 528) (mems 200) (mems 528) (fun i : V => if i.val=4 then mems 20390 else if i.val=9 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 790728).erase 18=mems 528584 := by decide +kernel
  exact .pivot _ _ _ _ _ 18 datum (by decide +kernel) (eq.symm ▸ g382)
theorem g384 : Good adj 4 (mems 270530) := by
  have datum : Data adj (mems 270530) (mems 2048) (mems 194) (mems 2048) (fun i : V => if i.val=11 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g385 : Good adj 4 (mems 794818) := by
  have datum : Data adj (mems 794818) (mems 544) (mems 194) (mems 544) (fun i : V => if i.val=5 then mems 36509 else if i.val=9 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 794818).erase 19=mems 270530 := by decide +kernel
  exact .pivot _ _ _ _ _ 19 datum (by decide +kernel) (eq.symm ▸ g384)
theorem g386 : Good adj 4 (mems 794816) := by
  have datum : Data adj (mems 794816) (mems 32) (mems 262336) (mems 32) (fun i : V => if i.val=5 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g387 : Good adj 4 (mems 798912) := by
  have datum : Data adj (mems 798912) (mems 20) (mems 524480) (mems 20) (fun i : V => if i.val=2 then mems 68923 else if i.val=4 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 798912).erase 12=mems 794816 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g386)
theorem g388 : Good adj 4 (mems 786566) := by
  have datum : Data adj (mems 786566) (mems 512) (mems 134) (mems 512) (fun i : V => if i.val=9 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g389 : Good adj 4 (mems 802950) := by
  have datum : Data adj (mems 802950) (mems 17) (mems 134) (mems 17) (fun i : V => if i.val=0 then mems 1050492 else if i.val=4 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 802950).erase 14=mems 786566 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g388)
theorem g390 : Good adj 4 (mems 794754) := by
  have datum : Data adj (mems 794754) (mems 32) (mems 262274) (mems 32) (fun i : V => if i.val=5 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g391 : Good adj 4 (mems 811138) := by
  have datum : Data adj (mems 811138) (mems 9) (mems 262274) (mems 9) (fun i : V => if i.val=0 then mems 1050492 else if i.val=3 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 811138).erase 14=mems 794754 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g390)
theorem g392 : Good adj 4 (mems 786572) := by
  have datum : Data adj (mems 786572) (mems 512) (mems 140) (mems 512) (fun i : V => if i.val=9 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g393 : Good adj 4 (mems 819340) := by
  have datum : Data adj (mems 819340) (mems 288) (mems 140) (mems 288) (fun i : V => if i.val=5 then mems 10195 else if i.val=8 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 819340).erase 15=mems 786572 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g392)
theorem g394 : Good adj 4 (mems 819336) := by
  have datum : Data adj (mems 819336) (mems 32) (mems 262280) (mems 32) (fun i : V => if i.val=5 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g395 : Good adj 4 (mems 823432) := by
  have datum : Data adj (mems 823432) (mems 18) (mems 524424) (mems 18) (fun i : V => if i.val=1 then mems 1050492 else if i.val=4 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 823432).erase 12=mems 819336 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g394)
theorem g396 : Good adj 4 (mems 819332) := by
  have datum : Data adj (mems 819332) (mems 32) (mems 262276) (mems 32) (fun i : V => if i.val=5 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g397 : Good adj 4 (mems 835716) := by
  have datum : Data adj (mems 835716) (mems 17) (mems 32900) (mems 17) (fun i : V => if i.val=0 then mems 1050492 else if i.val=4 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 835716).erase 14=mems 819332 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g396)
theorem g398 : Good adj 4 (mems 798848) := by
  have datum : Data adj (mems 798848) (mems 4) (mems 786560) (mems 4) (fun i : V => if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g399 : Good adj 4 (mems 831616) := by
  have datum : Data adj (mems 831616) (mems 34) (mems 262272) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 831616).erase 15=mems 798848 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g398)
theorem g400 : Good adj 4 (mems 848000) := by
  have datum : Data adj (mems 848000) (mems 25) (mems 32896) (mems 9) (fun i : V => if i.val=0 then mems 1050492 else if i.val=3 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 848000).erase 14=mems 831616 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g399)
theorem g401 : Good adj 4 (mems 851978) := by
  have datum : Data adj (mems 851978) (mems 512) (mems 10) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g402 : Good adj 4 (mems 655430) := by
  have datum : Data adj (mems 655430) (mems 1024) (mems 70) (mems 1024) (fun i : V => if i.val=10 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g403 : Good adj 4 (mems 917574) := by
  have datum : Data adj (mems 917574) (mems 768) (mems 70) (mems 768) (fun i : V => if i.val=8 then mems 36509 else if i.val=9 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 917574).erase 18=mems 655430 := by decide +kernel
  exact .pivot _ _ _ _ _ 18 datum (by decide +kernel) (eq.symm ▸ g402)
theorem g404 : Good adj 4 (mems 917570) := by
  have datum : Data adj (mems 917570) (mems 256) (mems 524354) (mems 256) (fun i : V => if i.val=8 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g405 : Good adj 4 (mems 925762) := by
  have datum : Data adj (mems 925762) (mems 40) (mems 262210) (mems 40) (fun i : V => if i.val=3 then mems 20390 else if i.val=5 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 925762).erase 13=mems 917570 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g404)
theorem g406 : Good adj 4 (mems 917510) := by
  have datum : Data adj (mems 917510) (mems 256) (mems 524294) (mems 256) (fun i : V => if i.val=8 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g407 : Good adj 4 (mems 933894) := by
  have datum : Data adj (mems 933894) (mems 9) (mems 262150) (mems 9) (fun i : V => if i.val=0 then mems 1050492 else if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 933894).erase 14=mems 917510 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g406)
theorem g408 : Good adj 4 (mems 925698) := by
  have datum : Data adj (mems 925698) (mems 8) (mems 786434) (mems 8) (fun i : V => if i.val=3 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g409 : Good adj 4 (mems 991234) := by
  have datum : Data adj (mems 991234) (mems 516) (mems 131074) (mems 4) (fun i : V => if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 991234).erase 16=mems 925698 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 datum (by decide +kernel) (eq.symm ▸ g408)
theorem g410 : Good adj 4 (mems 1007618) := by
  have datum : Data adj (mems 1007618) (mems 25) (mems 65538) (mems 17) (fun i : V => if i.val=0 then mems 1050492 else if i.val=4 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1007618).erase 14=mems 991234 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g409)
theorem g411 : Good adj 4 (mems 1050424) := by
  have datum : Data adj (mems 1050424) (mems 393216) (mems 1048608) (mems 393216) (fun i : V => if i.val=17 then mems 274625 else if i.val=18 then mems 202785 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g412 : Good adj 4 (mems 1050488) := by
  have datum : Data adj (mems 1050488) (mems 49152) (mems 1050112) (mems 49152) (fun i : V => if i.val=14 then mems 45697 else if i.val=15 then mems 156162 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1050488).erase 6=mems 1050424 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g411)
theorem g413 : Good adj 4 (mems 1050492) := by
  have datum : Data adj (mems 1050492) (mems 77824) (mems 1048832) (mems 77824) (fun i : V => if i.val=12 then mems 466947 else if i.val=13 then mems 235521 else if i.val=16 then mems 307329 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1050492).erase 2=mems 1050488 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g412)
theorem g414 : Good adj 4 (mems 1053544) := by
  have datum : Data adj (mems 1053544) (mems 32770) (mems 520) (mems 32770) (fun i : V => if i.val=1 then mems 36509 else if i.val=15 then mems 156162 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g415 : Good adj 4 (mems 1058640) := by
  have datum : Data adj (mems 1058640) (mems 264192) (mems 1088) (mems 264192) (fun i : V => if i.val=11 then mems 263407 else if i.val=18 then mems 104457 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g416 : Good adj 4 (mems 1057600) := by
  have datum : Data adj (mems 1057600) (mems 2048) (mems 832) (mems 2048) (fun i : V => if i.val=11 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g417 : Good adj 4 (mems 1061696) := by
  have datum : Data adj (mems 1061696) (mems 6) (mems 832) (mems 6) (fun i : V => if i.val=1 then mems 36509 else if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1061696).erase 12=mems 1057600 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g416)
theorem g418 : Good adj 4 (mems 1066788) := by
  have datum : Data adj (mems 1066788) (mems 524289) (mems 260) (mems 524289) (fun i : V => if i.val=0 then mems 526814 else if i.val=19 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g419 : Good adj 4 (mems 21280) := by
  have datum : Data adj (mems 21280) (mems 16) (mems 800) (mems 16) (fun i : V => if i.val=4 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g420 : Good adj 4 (mems 1069856) := by
  have datum : Data adj (mems 1069856) (mems 3) (mems 800) (mems 3) (fun i : V => if i.val=0 then mems 526814 else if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1069856).erase 20=mems 21280 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g419)
theorem g421 : Good adj 4 (mems 1058560) := by
  have datum : Data adj (mems 1058560) (mems 2048) (mems 1792) (mems 2048) (fun i : V => if i.val=11 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g422 : Good adj 4 (mems 1074944) := by
  have datum : Data adj (mems 1074944) (mems 9) (mems 1792) (mems 9) (fun i : V => if i.val=0 then mems 526814 else if i.val=3 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1074944).erase 14=mems 1058560 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g421)
theorem g423 : Good adj 4 (mems 29440) := by
  have datum : Data adj (mems 29440) (mems 4) (mems 17152) (mems 4) (fun i : V => if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g424 : Good adj 4 (mems 1078016) := by
  have datum : Data adj (mems 1078016) (mems 3) (mems 8960) (mems 3) (fun i : V => if i.val=0 then mems 526814 else if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1078016).erase 20=mems 29440 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g423)
theorem g425 : Good adj 4 (mems 1082908) := by
  have datum : Data adj (mems 1082908) (mems 4098) (mems 520) (mems 4098) (fun i : V => if i.val=1 then mems 7145 else if i.val=12 then mems 156162 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g426 : Good adj 4 (mems 1085960) := by
  have datum : Data adj (mems 1085960) (mems 2) (mems 520) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g427 : Good adj 4 (mems 1058320) := by
  have datum : Data adj (mems 1058320) (mems 2048) (mems 1552) (mems 2048) (fun i : V => if i.val=11 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g428 : Good adj 4 (mems 1091088) := by
  have datum : Data adj (mems 1091088) (mems 34) (mems 1552) (mems 34) (fun i : V => if i.val=1 then mems 7145 else if i.val=5 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1091088).erase 15=mems 1058320 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g427)
theorem g429 : Good adj 4 (mems 50692) := by
  have datum : Data adj (mems 50692) (mems 64) (mems 1540) (mems 64) (fun i : V => if i.val=6 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g430 : Good adj 4 (mems 1099268) := by
  have datum : Data adj (mems 1099268) (mems 3) (mems 1540) (mems 3) (fun i : V => if i.val=0 then mems 526814 else if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1099268).erase 20=mems 50692 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g429)
theorem g431 : Good adj 4 (mems 58880) := by
  have datum : Data adj (mems 58880) (mems 8) (mems 34304) (mems 8) (fun i : V => if i.val=3 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g432 : Good adj 4 (mems 1107456) := by
  have datum : Data adj (mems 1107456) (mems 3) (mems 9728) (mems 3) (fun i : V => if i.val=0 then mems 526814 else if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1107456).erase 20=mems 58880 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g431)
theorem g433 : Good adj 4 (mems 1115448) := by
  have datum : Data adj (mems 1115448) (mems 131200) (mems 48) (mems 131200) (fun i : V => if i.val=7 then mems 133751 else if i.val=17 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g434 : Good adj 4 (mems 1114408) := by
  have datum : Data adj (mems 1114408) (mems 128) (mems 296) (mems 128) (fun i : V => if i.val=7 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g435 : Good adj 4 (mems 1118504) := by
  have datum : Data adj (mems 1118504) (mems 6) (mems 296) (mems 6) (fun i : V => if i.val=1 then mems 36509 else if i.val=2 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1118504).erase 12=mems 1114408 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g434)
theorem g436 : Good adj 4 (mems 1058064) := by
  have datum : Data adj (mems 1058064) (mems 2048) (mems 1296) (mems 2048) (fun i : V => if i.val=11 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g437 : Good adj 4 (mems 1123600) := by
  have datum : Data adj (mems 1123600) (mems 132) (mems 1296) (mems 132) (fun i : V => if i.val=2 then mems 7145 else if i.val=7 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1123600).erase 16=mems 1058064 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 datum (by decide +kernel) (eq.symm ▸ g436)
theorem g438 : Good adj 4 (mems 1115424) := by
  have datum : Data adj (mems 1115424) (mems 128) (mems 1312) (mems 128) (fun i : V => if i.val=7 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g439 : Good adj 4 (mems 1131808) := by
  have datum : Data adj (mems 1131808) (mems 65) (mems 1312) (mems 65) (fun i : V => if i.val=0 then mems 526814 else if i.val=6 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1131808).erase 14=mems 1115424 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g438)
theorem g440 : Good adj 4 (mems 86304) := by
  have datum : Data adj (mems 86304) (mems 4) (mems 16672) (mems 4) (fun i : V => if i.val=2 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g441 : Good adj 4 (mems 1134880) := by
  have datum : Data adj (mems 1134880) (mems 3) (mems 65824) (mems 3) (fun i : V => if i.val=0 then mems 526814 else if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1134880).erase 20=mems 86304 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g440)
theorem g442 : Good adj 4 (mems 1139968) := by
  have datum : Data adj (mems 1139968) (mems 5) (mems 1280) (mems 5) (fun i : V => if i.val=0 then mems 526814 else if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g443 : Good adj 4 (mems 1115160) := by
  have datum : Data adj (mems 1115160) (mems 128) (mems 1048) (mems 128) (fun i : V => if i.val=7 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g444 : Good adj 4 (mems 1147928) := by
  have datum : Data adj (mems 1147928) (mems 66) (mems 1048) (mems 66) (fun i : V => if i.val=1 then mems 7145 else if i.val=6 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1147928).erase 15=mems 1115160 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g443)
theorem g445 : Good adj 4 (mems 1123344) := by
  have datum : Data adj (mems 1123344) (mems 4) (mems 1049616) (mems 4) (fun i : V => if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g446 : Good adj 4 (mems 1156112) := by
  have datum : Data adj (mems 1156112) (mems 34) (mems 66576) (mems 34) (fun i : V => if i.val=1 then mems 7145 else if i.val=5 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1156112).erase 15=mems 1123344 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g445)
theorem g447 : Good adj 4 (mems 1180276) := by
  have datum : Data adj (mems 1180276) (mems 65664) (mems 48) (mems 65664) (fun i : V => if i.val=7 then mems 68923 else if i.val=16 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g448 : Good adj 4 (mems 135776) := by
  have datum : Data adj (mems 135776) (mems 1024) (mems 608) (mems 1024) (fun i : V => if i.val=10 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g449 : Good adj 4 (mems 1184352) := by
  have datum : Data adj (mems 1184352) (mems 130) (mems 608) (mems 130) (fun i : V => if i.val=1 then mems 36509 else if i.val=7 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1184352).erase 20=mems 135776 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g448)
theorem g450 : Good adj 4 (mems 1057360) := by
  have datum : Data adj (mems 1057360) (mems 2048) (mems 592) (mems 2048) (fun i : V => if i.val=11 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g451 : Good adj 4 (mems 1188432) := by
  have datum : Data adj (mems 1188432) (mems 136) (mems 592) (mems 136) (fun i : V => if i.val=3 then mems 20390 else if i.val=7 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1188432).erase 17=mems 1057360 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 datum (by decide +kernel) (eq.symm ▸ g450)
theorem g452 : Good adj 4 (mems 1188416) := by
  have datum : Data adj (mems 1188416) (mems 8) (mems 1049152) (mems 8) (fun i : V => if i.val=3 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g453 : Good adj 4 (mems 1192512) := by
  have datum : Data adj (mems 1192512) (mems 6) (mems 131648) (mems 6) (fun i : V => if i.val=1 then mems 36509 else if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1192512).erase 12=mems 1188416 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g452)
theorem g454 : Good adj 4 (mems 1180196) := by
  have datum : Data adj (mems 1180196) (mems 128) (mems 548) (mems 128) (fun i : V => if i.val=7 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g455 : Good adj 4 (mems 1196580) := by
  have datum : Data adj (mems 1196580) (mems 9) (mems 548) (mems 9) (fun i : V => if i.val=0 then mems 526814 else if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1196580).erase 14=mems 1180196 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g454)
theorem g456 : Good adj 4 (mems 152096) := by
  have datum : Data adj (mems 152096) (mems 8) (mems 4640) (mems 8) (fun i : V => if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g457 : Good adj 4 (mems 1200672) := by
  have datum : Data adj (mems 1200672) (mems 3) (mems 131616) (mems 3) (fun i : V => if i.val=0 then mems 526814 else if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1200672).erase 20=mems 152096 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g456)
theorem g458 : Good adj 4 (mems 164372) := by
  have datum : Data adj (mems 164372) (mems 256) (mems 532) (mems 256) (fun i : V => if i.val=8 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g459 : Good adj 4 (mems 1212948) := by
  have datum : Data adj (mems 1212948) (mems 130) (mems 532) (mems 130) (fun i : V => if i.val=1 then mems 7145 else if i.val=7 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1212948).erase 20=mems 164372 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g458)
theorem g460 : Good adj 4 (mems 1221136) := by
  have datum : Data adj (mems 1221136) (mems 10) (mems 528) (mems 10) (fun i : V => if i.val=1 then mems 7145 else if i.val=3 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g461 : Good adj 4 (mems 180740) := by
  have datum : Data adj (mems 180740) (mems 8) (mems 33284) (mems 8) (fun i : V => if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g462 : Good adj 4 (mems 1229316) := by
  have datum : Data adj (mems 1229316) (mems 3) (mems 131588) (mems 3) (fun i : V => if i.val=0 then mems 526814 else if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1229316).erase 20=mems 180740 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g461)
theorem g463 : Good adj 4 (mems 193024) := by
  have datum : Data adj (mems 193024) (mems 10) (mems 512) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g464 : Good adj 4 (mems 1241600) := by
  have datum : Data adj (mems 1241600) (mems 131) (mems 8704) (mems 129) (fun i : V => if i.val=0 then mems 526814 else if i.val=7 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1241600).erase 20=mems 193024 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g463)
theorem g465 : Good adj 4 (mems 1245232) := by
  have datum : Data adj (mems 1245232) (mems 128) (mems 48) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g466 : Good adj 4 (mems 1311852) := by
  have datum : Data adj (mems 1311852) (mems 10240) (mems 1088) (mems 10240) (fun i : V => if i.val=11 then mems 10195 else if i.val=13 then mems 55936 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g467 : Good adj 4 (mems 1310824) := by
  have datum : Data adj (mems 1310824) (mems 2048) (mems 104) (mems 2048) (fun i : V => if i.val=11 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g468 : Good adj 4 (mems 1314920) := by
  have datum : Data adj (mems 1314920) (mems 18) (mems 104) (mems 18) (fun i : V => if i.val=1 then mems 36509 else if i.val=4 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1314920).erase 12=mems 1310824 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g467)
theorem g469 : Good adj 4 (mems 1320000) := by
  have datum : Data adj (mems 1320000) (mems 2048) (mems 1088) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g470 : Good adj 4 (mems 1311780) := by
  have datum : Data adj (mems 1311780) (mems 2048) (mems 1060) (mems 2048) (fun i : V => if i.val=11 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g471 : Good adj 4 (mems 1328164) := by
  have datum : Data adj (mems 1328164) (mems 17) (mems 1060) (mems 17) (fun i : V => if i.val=0 then mems 526814 else if i.val=4 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1328164).erase 14=mems 1311780 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g470)
theorem g472 : Good adj 4 (mems 1311756) := by
  have datum : Data adj (mems 1311756) (mems 2048) (mems 1036) (mems 2048) (fun i : V => if i.val=11 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g473 : Good adj 4 (mems 1344524) := by
  have datum : Data adj (mems 1344524) (mems 258) (mems 1036) (mems 258) (fun i : V => if i.val=1 then mems 7145 else if i.val=8 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1344524).erase 15=mems 1311756 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g472)
theorem g474 : Good adj 4 (mems 312324) := by
  have datum : Data adj (mems 312324) (mems 16) (mems 33796) (mems 16) (fun i : V => if i.val=4 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g475 : Good adj 4 (mems 1360900) := by
  have datum : Data adj (mems 1360900) (mems 3) (mems 263172) (mems 3) (fun i : V => if i.val=0 then mems 526814 else if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1360900).erase 20=mems 312324 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g474)
theorem g476 : Good adj 4 (mems 1311784) := by
  have datum : Data adj (mems 1311784) (mems 2048) (mems 1064) (mems 2048) (fun i : V => if i.val=11 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g477 : Good adj 4 (mems 1377320) := by
  have datum : Data adj (mems 1377320) (mems 640) (mems 1064) (mems 640) (fun i : V => if i.val=7 then mems 133751 else if i.val=9 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1377320).erase 16=mems 1311784 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 datum (by decide +kernel) (eq.symm ▸ g476)
theorem g478 : Good adj 4 (mems 1376296) := by
  have datum : Data adj (mems 1376296) (mems 128) (mems 262184) (mems 128) (fun i : V => if i.val=7 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g479 : Good adj 4 (mems 1380392) := by
  have datum : Data adj (mems 1380392) (mems 6) (mems 262184) (mems 6) (fun i : V => if i.val=1 then mems 36509 else if i.val=2 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1380392).erase 12=mems 1376296 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g478)
theorem g480 : Good adj 4 (mems 1377312) := by
  have datum : Data adj (mems 1377312) (mems 128) (mems 263200) (mems 128) (fun i : V => if i.val=7 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g481 : Good adj 4 (mems 1393696) := by
  have datum : Data adj (mems 1393696) (mems 17) (mems 66592) (mems 17) (fun i : V => if i.val=0 then mems 526814 else if i.val=4 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1393696).erase 14=mems 1377312 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g480)
theorem g482 : Good adj 4 (mems 1377288) := by
  have datum : Data adj (mems 1377288) (mems 128) (mems 263176) (mems 128) (fun i : V => if i.val=7 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g483 : Good adj 4 (mems 1410056) := by
  have datum : Data adj (mems 1410056) (mems 66) (mems 263176) (mems 66) (fun i : V => if i.val=1 then mems 7145 else if i.val=6 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1410056).erase 15=mems 1377288 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g482)
theorem g484 : Good adj 4 (mems 369664) := by
  have datum : Data adj (mems 369664) (mems 4) (mems 295936) (mems 4) (fun i : V => if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g485 : Good adj 4 (mems 1418240) := by
  have datum : Data adj (mems 1418240) (mems 2050) (mems 66560) (mems 2) (fun i : V => if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1418240).erase 20=mems 369664 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g484)
theorem g486 : Good adj 4 (mems 1434624) := by
  have datum : Data adj (mems 1434624) (mems 73) (mems 263168) (mems 9) (fun i : V => if i.val=0 then mems 526814 else if i.val=3 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1434624).erase 14=mems 1418240 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g485)
theorem g487 : Good adj 4 (mems 1310820) := by
  have datum : Data adj (mems 1310820) (mems 2048) (mems 100) (mems 2048) (fun i : V => if i.val=11 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g488 : Good adj 4 (mems 1441892) := by
  have datum : Data adj (mems 1441892) (mems 384) (mems 100) (mems 384) (fun i : V => if i.val=7 then mems 68923 else if i.val=8 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1441892).erase 17=mems 1310820 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 datum (by decide +kernel) (eq.symm ▸ g487)
theorem g489 : Good adj 4 (mems 1441888) := by
  have datum : Data adj (mems 1441888) (mems 128) (mems 262240) (mems 128) (fun i : V => if i.val=7 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g490 : Good adj 4 (mems 1445984) := by
  have datum : Data adj (mems 1445984) (mems 18) (mems 131168) (mems 18) (fun i : V => if i.val=1 then mems 36509 else if i.val=4 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1445984).erase 12=mems 1441888 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g489)
theorem g491 : Good adj 4 (mems 1441828) := by
  have datum : Data adj (mems 1441828) (mems 128) (mems 262180) (mems 128) (fun i : V => if i.val=7 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g492 : Good adj 4 (mems 1458212) := by
  have datum : Data adj (mems 1458212) (mems 9) (mems 262180) (mems 9) (fun i : V => if i.val=0 then mems 526814 else if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1458212).erase 14=mems 1441828 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g491)
theorem g493 : Good adj 4 (mems 462880) := by
  have datum : Data adj (mems 462880) (mems 4) (mems 393248) (mems 4) (fun i : V => if i.val=2 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g494 : Good adj 4 (mems 1511456) := by
  have datum : Data adj (mems 1511456) (mems 130) (mems 262176) (mems 2) (fun i : V => if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1511456).erase 20=mems 462880 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g493)
theorem g495 : Good adj 4 (mems 1527840) := by
  have datum : Data adj (mems 1527840) (mems 25) (mems 65568) (mems 9) (fun i : V => if i.val=0 then mems 526814 else if i.val=3 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1527840).erase 14=mems 1511456 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g494)
theorem g496 : Good adj 4 (mems 1573212) := by
  have datum : Data adj (mems 1573212) (mems 16385) (mems 260) (mems 16385) (fun i : V => if i.val=0 then mems 20390 else if i.val=14 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g497 : Good adj 4 (mems 528712) := by
  have datum : Data adj (mems 528712) (mems 1024) (mems 328) (mems 1024) (fun i : V => if i.val=10 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g498 : Good adj 4 (mems 1577288) := by
  have datum : Data adj (mems 1577288) (mems 3) (mems 328) (mems 3) (fun i : V => if i.val=0 then mems 20390 else if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1577288).erase 20=mems 528712 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g497)
theorem g499 : Good adj 4 (mems 1057104) := by
  have datum : Data adj (mems 1057104) (mems 2048) (mems 336) (mems 2048) (fun i : V => if i.val=11 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g500 : Good adj 4 (mems 1581392) := by
  have datum : Data adj (mems 1581392) (mems 33) (mems 336) (mems 33) (fun i : V => if i.val=0 then mems 20390 else if i.val=5 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1581392).erase 19=mems 1057104 := by decide +kernel
  exact .pivot _ _ _ _ _ 19 datum (by decide +kernel) (eq.symm ▸ g499)
theorem g501 : Good adj 4 (mems 536896) := by
  have datum : Data adj (mems 536896) (mems 4) (mems 524608) (mems 4) (fun i : V => if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g502 : Good adj 4 (mems 1585472) := by
  have datum : Data adj (mems 1585472) (mems 3) (mems 8512) (mems 3) (fun i : V => if i.val=0 then mems 20390 else if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1585472).erase 20=mems 536896 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g501)
theorem g503 : Good adj 4 (mems 1589508) := by
  have datum : Data adj (mems 1589508) (mems 1) (mems 260) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g504 : Good adj 4 (mems 557084) := by
  have datum : Data adj (mems 557084) (mems 32) (mems 28) (mems 32) (fun i : V => if i.val=5 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g505 : Good adj 4 (mems 1605660) := by
  have datum : Data adj (mems 1605660) (mems 3) (mems 28) (mems 3) (fun i : V => if i.val=0 then mems 20390 else if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1605660).erase 20=mems 557084 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g504)
theorem g506 : Good adj 4 (mems 590104) := by
  have datum : Data adj (mems 590104) (mems 512) (mems 280) (mems 512) (fun i : V => if i.val=9 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g507 : Good adj 4 (mems 1638680) := by
  have datum : Data adj (mems 1638680) (mems 129) (mems 280) (mems 129) (fun i : V => if i.val=0 then mems 20390 else if i.val=7 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1638680).erase 20=mems 590104 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g506)
theorem g508 : Good adj 4 (mems 594184) := by
  have datum : Data adj (mems 594184) (mems 4) (mems 524552) (mems 4) (fun i : V => if i.val=2 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g509 : Good adj 4 (mems 1642760) := by
  have datum : Data adj (mems 1642760) (mems 3) (mems 65800) (mems 3) (fun i : V => if i.val=0 then mems 20390 else if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1642760).erase 20=mems 594184 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g508)
theorem g510 : Good adj 4 (mems 1646864) := by
  have datum : Data adj (mems 1646864) (mems 5) (mems 272) (mems 5) (fun i : V => if i.val=0 then mems 20390 else if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g511 : Good adj 4 (mems 618752) := by
  have datum : Data adj (mems 618752) (mems 5) (mems 256) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g512 : Good adj 4 (mems 1667328) := by
  have datum : Data adj (mems 1667328) (mems 131) (mems 8448) (mems 130) (fun i : V => if i.val=1 then mems 36509 else if i.val=7 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1667328).erase 20=mems 618752 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g511)
theorem g513 : Good adj 4 (mems 622616) := by
  have datum : Data adj (mems 622616) (mems 32) (mems 65560) (mems 32) (fun i : V => if i.val=5 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g514 : Good adj 4 (mems 1671192) := by
  have datum : Data adj (mems 1671192) (mems 3) (mems 65560) (mems 3) (fun i : V => if i.val=0 then mems 20390 else if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1671192).erase 20=mems 622616 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g513)
theorem g515 : Good adj 4 (mems 655444) := by
  have datum : Data adj (mems 655444) (mems 1024) (mems 84) (mems 1024) (fun i : V => if i.val=10 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g516 : Good adj 4 (mems 1704020) := by
  have datum : Data adj (mems 1704020) (mems 129) (mems 84) (mems 129) (fun i : V => if i.val=0 then mems 20390 else if i.val=7 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1704020).erase 20=mems 655444 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g515)
theorem g517 : Good adj 4 (mems 1187920) := by
  have datum : Data adj (mems 1187920) (mems 8) (mems 1048656) (mems 8) (fun i : V => if i.val=3 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g518 : Good adj 4 (mems 1712208) := by
  have datum : Data adj (mems 1712208) (mems 33) (mems 131152) (mems 33) (fun i : V => if i.val=0 then mems 20390 else if i.val=5 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1712208).erase 19=mems 1187920 := by decide +kernel
  exact .pivot _ _ _ _ _ 19 datum (by decide +kernel) (eq.symm ▸ g517)
theorem g519 : Good adj 4 (mems 688148) := by
  have datum : Data adj (mems 688148) (mems 32) (mems 131092) (mems 32) (fun i : V => if i.val=5 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g520 : Good adj 4 (mems 1736724) := by
  have datum : Data adj (mems 1736724) (mems 3) (mems 131092) (mems 3) (fun i : V => if i.val=0 then mems 20390 else if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1736724).erase 20=mems 688148 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g519)
theorem g521 : Good adj 4 (mems 237584) := by
  have datum : Data adj (mems 237584) (mems 4) (mems 163856) (mems 4) (fun i : V => if i.val=2 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g522 : Good adj 4 (mems 1286160) := by
  have datum : Data adj (mems 1286160) (mems 130) (mems 8208) (mems 2) (fun i : V => if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1286160).erase 20=mems 237584 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g521)
theorem g523 : Good adj 4 (mems 1810448) := by
  have datum : Data adj (mems 1810448) (mems 545) (mems 131088) (mems 513) (fun i : V => if i.val=0 then mems 20390 else if i.val=9 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1810448).erase 19=mems 1286160 := by decide +kernel
  exact .pivot _ _ _ _ _ 19 datum (by decide +kernel) (eq.symm ▸ g522)
theorem g524 : Good adj 4 (mems 1310796) := by
  have datum : Data adj (mems 1310796) (mems 2048) (mems 76) (mems 2048) (fun i : V => if i.val=11 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g525 : Good adj 4 (mems 1835084) := by
  have datum : Data adj (mems 1835084) (mems 513) (mems 76) (mems 513) (fun i : V => if i.val=0 then mems 20390 else if i.val=9 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1835084).erase 19=mems 1310796 := by decide +kernel
  exact .pivot _ _ _ _ _ 19 datum (by decide +kernel) (eq.symm ▸ g524)
theorem g526 : Good adj 4 (mems 790600) := by
  have datum : Data adj (mems 790600) (mems 16) (mems 524360) (mems 16) (fun i : V => if i.val=4 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g527 : Good adj 4 (mems 1839176) := by
  have datum : Data adj (mems 1839176) (mems 3) (mems 262216) (mems 3) (fun i : V => if i.val=0 then mems 20390 else if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1839176).erase 20=mems 790600 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g526)
theorem g528 : Good adj 4 (mems 819212) := by
  have datum : Data adj (mems 819212) (mems 32) (mems 262156) (mems 32) (fun i : V => if i.val=5 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g529 : Good adj 4 (mems 1867788) := by
  have datum : Data adj (mems 1867788) (mems 3) (mems 262156) (mems 3) (fun i : V => if i.val=0 then mems 20390 else if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1867788).erase 20=mems 819212 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g528)
theorem g530 : Good adj 4 (mems 888840) := by
  have datum : Data adj (mems 888840) (mems 514) (mems 8) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g531 : Good adj 4 (mems 1937416) := by
  have datum : Data adj (mems 1937416) (mems 131) (mems 262152) (mems 129) (fun i : V => if i.val=0 then mems 20390 else if i.val=7 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1937416).erase 20=mems 888840 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g530)
theorem g532 : Good adj 4 (mems 917572) := by
  have datum : Data adj (mems 917572) (mems 256) (mems 524356) (mems 256) (fun i : V => if i.val=8 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g533 : Good adj 4 (mems 1966148) := by
  have datum : Data adj (mems 1966148) (mems 129) (mems 262212) (mems 129) (fun i : V => if i.val=0 then mems 20390 else if i.val=7 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1966148).erase 20=mems 917572 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g532)
theorem g534 : Good adj 4 (mems 405568) := by
  have datum : Data adj (mems 405568) (mems 4) (mems 393280) (mems 4) (fun i : V => if i.val=2 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g535 : Good adj 4 (mems 1454144) := by
  have datum : Data adj (mems 1454144) (mems 2050) (mems 131136) (mems 2) (fun i : V => if i.val=1 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1454144).erase 20=mems 405568 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g534)
theorem g536 : Good adj 4 (mems 1978432) := by
  have datum : Data adj (mems 1978432) (mems 1057) (mems 262208) (mems 33) (fun i : V => if i.val=0 then mems 20390 else if i.val=5 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1978432).erase 19=mems 1454144 := by decide +kernel
  exact .pivot _ _ _ _ _ 19 datum (by decide +kernel) (eq.symm ▸ g535)
theorem g537 : Good adj 4 (mems 966660) := by
  have datum : Data adj (mems 966660) (mems 257) (mems 4) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g538 : Good adj 4 (mems 2015236) := by
  have datum : Data adj (mems 2015236) (mems 131) (mems 262148) (mems 130) (fun i : V => if i.val=1 then mems 7145 else if i.val=7 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2015236).erase 20=mems 966660 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g537)
theorem g539 : Good adj 4 (mems 1974272) := by
  have datum : Data adj (mems 1974272) (mems 2048) (mems 655360) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g540 : Good adj 4 (mems 2039808) := by
  have datum : Data adj (mems 2039808) (mems 640) (mems 8192) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2039808).erase 16=mems 1974272 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 datum (by decide +kernel) (eq.symm ▸ g539)
theorem g541 : Good adj 4 (mems 2072576) := by
  have datum : Data adj (mems 2072576) (mems 290) (mems 65536) (mems 2) (fun i : V => if i.val=1 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2072576).erase 15=mems 2039808 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g540)
theorem g542 : Good adj 4 (mems 2088960) := by
  have datum : Data adj (mems 2088960) (mems 89) (mems 0) (mems 16) (fun i : V => if i.val=4 then mems 7145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2088960).erase 14=mems 2072576 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g541)
theorem g543 : Good adj 4 (mems 757760) := by
  have datum : Data adj (mems 757760) (mems 1024) (mems 98304) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g544 : Good adj 4 (mems 1019904) := by
  have datum : Data adj (mems 1019904) (mems 768) (mems 4096) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1019904).erase 18=mems 757760 := by decide +kernel
  exact .pivot _ _ _ _ _ 18 datum (by decide +kernel) (eq.symm ▸ g543)
theorem g545 : Good adj 4 (mems 1036288) := by
  have datum : Data adj (mems 1036288) (mems 81) (mems 131072) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1036288).erase 14=mems 1019904 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g544)
theorem g546 : Good adj 4 (mems 2084864) := by
  have datum : Data adj (mems 2084864) (mems 2179) (mems 0) (mems 2048) (fun i : V => if i.val=11 then mems 10195 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2084864).erase 20=mems 1036288 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g545)
theorem g547 : Good adj 4 (mems 2076672) := by
  have datum : Data adj (mems 2076672) (mems 1046) (mems 0) (mems 16) (fun i : V => if i.val=4 then mems 20390 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2076672).erase 12=mems 2072576 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g541)
theorem g548 : Good adj 4 (mems 1978368) := by
  have datum : Data adj (mems 1978368) (mems 3072) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g549 : Good adj 4 (mems 2043904) := by
  have datum : Data adj (mems 2043904) (mems 644) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2043904).erase 16=mems 1978368 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 datum (by decide +kernel) (eq.symm ▸ g548)
theorem g550 : Good adj 4 (mems 2060288) := by
  have datum : Data adj (mems 2060288) (mems 89) (mems 0) (mems 64) (fun i : V => if i.val=6 then mems 36509 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2060288).erase 14=mems 2043904 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g549)
theorem g551 : Good adj 4 (mems 929792) := by
  have datum : Data adj (mems 929792) (mems 1024) (mems 270336) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g552 : Good adj 4 (mems 962560) := by
  have datum : Data adj (mems 962560) (mems 288) (mems 4096) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 962560).erase 15=mems 929792 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g551)
theorem g553 : Good adj 4 (mems 978944) := by
  have datum : Data adj (mems 978944) (mems 25) (mems 32768) (mems 1) (fun i : V => if i.val=0 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 978944).erase 14=mems 962560 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g552)
theorem g554 : Good adj 4 (mems 2027520) := by
  have datum : Data adj (mems 2027520) (mems 2179) (mems 0) (mems 128) (fun i : V => if i.val=7 then mems 68923 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2027520).erase 20=mems 978944 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g553)
theorem g555 : Good adj 4 (mems 876544) := by
  have datum : Data adj (mems 876544) (mems 512) (mems 24576) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g556 : Good adj 4 (mems 909312) := by
  have datum : Data adj (mems 909312) (mems 96) (mems 262144) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 909312).erase 15=mems 876544 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 datum (by decide +kernel) (eq.symm ▸ g555)
theorem g557 : Good adj 4 (mems 913408) := by
  have datum : Data adj (mems 913408) (mems 22) (mems 524288) (mems 2) (fun i : V => if i.val=1 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 913408).erase 12=mems 909312 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g556)
theorem g558 : Good adj 4 (mems 1961984) := by
  have datum : Data adj (mems 1961984) (mems 2179) (mems 0) (mems 128) (fun i : V => if i.val=7 then mems 133751 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1961984).erase 20=mems 913408 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g557)
theorem g559 : Good adj 4 (mems 774144) := by
  have datum : Data adj (mems 774144) (mems 1088) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g560 : Good adj 4 (mems 782336) := by
  have datum : Data adj (mems 782336) (mems 44) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 782336).erase 13=mems 774144 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g559)
theorem g561 : Good adj 4 (mems 1830912) := by
  have datum : Data adj (mems 1830912) (mems 2179) (mems 0) (mems 2048) (fun i : V => if i.val=11 then mems 263407 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1830912).erase 20=mems 782336 := by decide +kernel
  exact .pivot _ _ _ _ _ 20 datum (by decide +kernel) (eq.symm ▸ g560)
theorem g562 : Good adj 4 (mems 1417216) := by
  have datum : Data adj (mems 1417216) (mems 2048) (mems 98304) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g563 : Good adj 4 (mems 1548288) := by
  have datum : Data adj (mems 1548288) (mems 384) (mems 8192) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1548288).erase 17=mems 1417216 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 datum (by decide +kernel) (eq.symm ▸ g562)
theorem g564 : Good adj 4 (mems 1564672) := by
  have datum : Data adj (mems 1564672) (mems 73) (mems 262144) (mems 1) (fun i : V => if i.val=0 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1564672).erase 14=mems 1548288 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 datum (by decide +kernel) (eq.symm ▸ g563)
theorem g565 : Good adj 4 (mems 1568768) := by
  have datum : Data adj (mems 1568768) (mems 1046) (mems 0) (mems 1024) (fun i : V => if i.val=10 then mems 526814 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1568768).erase 12=mems 1564672 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (eq.symm ▸ g564)
theorem g566 : Good adj 4 (mems 1044480) := by
  have datum : Data adj (mems 1044480) (mems 2092) (mems 0) (mems 2048) (fun i : V => if i.val=11 then mems 1050492 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1044480).erase 13=mems 1036288 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (eq.symm ▸ g545)
theorem s567 : Safe 4 (mems 2093056) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 2093056) (mems 437) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 2093056 from (by rw [eq])) datum
    have stable : ∀ a∈mems 4095,∀ b∈mems 4095,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 4095) (mems 437) (mems 2093056) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 437).card+0 ≤ 41+(mems 0).card+(masks adj (mems 437) (mems 2093056)).card := by decide +kernel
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
    · intro _; have eq : (mems 2093056).erase 12=mems 2088960 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (12 : V))
      rw [eq]; exact (fromGood g542)
    · intro _; have eq : (mems 2093056).erase 13=mems 2084864 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (13 : V))
      rw [eq]; exact (fromGood g546)
    · intro _; have eq : (mems 2093056).erase 14=mems 2076672 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (14 : V))
      rw [eq]; exact (fromGood g547)
    · intro _; have eq : (mems 2093056).erase 15=mems 2060288 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (15 : V))
      rw [eq]; exact (fromGood g550)
    · intro _; have eq : (mems 2093056).erase 16=mems 2027520 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (16 : V))
      rw [eq]; exact (fromGood g554)
    · intro _; have eq : (mems 2093056).erase 17=mems 1961984 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (17 : V))
      rw [eq]; exact (fromGood g558)
    · intro _; have eq : (mems 2093056).erase 18=mems 1830912 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (18 : V))
      rw [eq]; exact (fromGood g561)
    · intro _; have eq : (mems 2093056).erase 19=mems 1568768 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (19 : V))
      rw [eq]; exact (fromGood g565)
    · intro _; have eq : (mems 2093056).erase 20=mems 1044480 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (20 : V))
      rw [eq]; exact (fromGood g566)
theorem rootsSafe (i : Fin 197) : Safe 4 (zone i) := by
  fin_cases i
  · exact s185
  · exact (fromGood g188)
  · exact (fromGood g191)
  · exact (fromGood g192)
  · exact (fromGood g196)
  · exact (fromGood g197)
  · exact (fromGood g198)
  · exact (fromGood g200)
  · exact (fromGood g203)
  · exact (fromGood g204)
  · exact (fromGood g205)
  · exact (fromGood g207)
  · exact (fromGood g208)
  · exact (fromGood g210)
  · exact (fromGood g212)
  · exact (fromGood g214)
  · exact (fromGood g218)
  · exact (fromGood g219)
  · exact (fromGood g220)
  · exact (fromGood g221)
  · exact (fromGood g222)
  · exact (fromGood g224)
  · exact (fromGood g226)
  · exact (fromGood g227)
  · exact (fromGood g229)
  · exact (fromGood g231)
  · exact (fromGood g232)
  · exact (fromGood g235)
  · exact (fromGood g236)
  · exact (fromGood g237)
  · exact (fromGood g239)
  · exact (fromGood g240)
  · exact (fromGood g242)
  · exact (fromGood g243)
  · exact (fromGood g244)
  · exact (fromGood g246)
  · exact (fromGood g248)
  · exact (fromGood g250)
  · exact (fromGood g252)
  · exact (fromGood g253)
  · exact (fromGood g254)
  · exact (fromGood g256)
  · exact (fromGood g258)
  · exact (fromGood g260)
  · exact (fromGood g262)
  · exact (fromGood g264)
  · exact (fromGood g266)
  · exact (fromGood g268)
  · exact (fromGood g271)
  · exact (fromGood g272)
  · exact (fromGood g273)
  · exact (fromGood g275)
  · exact (fromGood g276)
  · exact (fromGood g277)
  · exact (fromGood g279)
  · exact (fromGood g280)
  · exact (fromGood g282)
  · exact (fromGood g284)
  · exact (fromGood g286)
  · exact (fromGood g288)
  · exact (fromGood g290)
  · exact (fromGood g291)
  · exact (fromGood g293)
  · exact (fromGood g295)
  · exact (fromGood g297)
  · exact (fromGood g299)
  · exact (fromGood g301)
  · exact (fromGood g303)
  · exact (fromGood g305)
  · exact (fromGood g306)
  · exact (fromGood g308)
  · exact (fromGood g310)
  · exact (fromGood g312)
  · exact (fromGood g314)
  · exact (fromGood g315)
  · exact (fromGood g317)
  · exact (fromGood g319)
  · exact (fromGood g321)
  · exact (fromGood g323)
  · exact (fromGood g325)
  · exact (fromGood g328)
  · exact (fromGood g329)
  · exact (fromGood g330)
  · exact (fromGood g332)
  · exact (fromGood g333)
  · exact (fromGood g335)
  · exact (fromGood g337)
  · exact (fromGood g338)
  · exact (fromGood g339)
  · exact (fromGood g341)
  · exact (fromGood g342)
  · exact (fromGood g344)
  · exact (fromGood g346)
  · exact (fromGood g347)
  · exact (fromGood g349)
  · exact (fromGood g351)
  · exact (fromGood g353)
  · exact (fromGood g354)
  · exact (fromGood g355)
  · exact (fromGood g357)
  · exact (fromGood g359)
  · exact (fromGood g360)
  · exact (fromGood g361)
  · exact (fromGood g363)
  · exact (fromGood g365)
  · exact (fromGood g367)
  · exact (fromGood g369)
  · exact (fromGood g371)
  · exact (fromGood g373)
  · exact (fromGood g375)
  · exact (fromGood g377)
  · exact (fromGood g380)
  · exact (fromGood g381)
  · exact (fromGood g383)
  · exact (fromGood g385)
  · exact (fromGood g387)
  · exact (fromGood g389)
  · exact (fromGood g391)
  · exact (fromGood g393)
  · exact (fromGood g395)
  · exact (fromGood g397)
  · exact (fromGood g400)
  · exact (fromGood g401)
  · exact (fromGood g403)
  · exact (fromGood g405)
  · exact (fromGood g407)
  · exact (fromGood g410)
  · exact (fromGood g413)
  · exact (fromGood g414)
  · exact (fromGood g415)
  · exact (fromGood g417)
  · exact (fromGood g418)
  · exact (fromGood g420)
  · exact (fromGood g422)
  · exact (fromGood g424)
  · exact (fromGood g425)
  · exact (fromGood g426)
  · exact (fromGood g428)
  · exact (fromGood g430)
  · exact (fromGood g432)
  · exact (fromGood g433)
  · exact (fromGood g435)
  · exact (fromGood g437)
  · exact (fromGood g439)
  · exact (fromGood g441)
  · exact (fromGood g442)
  · exact (fromGood g444)
  · exact (fromGood g446)
  · exact (fromGood g447)
  · exact (fromGood g449)
  · exact (fromGood g451)
  · exact (fromGood g453)
  · exact (fromGood g455)
  · exact (fromGood g457)
  · exact (fromGood g459)
  · exact (fromGood g460)
  · exact (fromGood g462)
  · exact (fromGood g464)
  · exact (fromGood g465)
  · exact (fromGood g466)
  · exact (fromGood g468)
  · exact (fromGood g469)
  · exact (fromGood g471)
  · exact (fromGood g473)
  · exact (fromGood g475)
  · exact (fromGood g477)
  · exact (fromGood g479)
  · exact (fromGood g481)
  · exact (fromGood g483)
  · exact (fromGood g486)
  · exact (fromGood g488)
  · exact (fromGood g490)
  · exact (fromGood g492)
  · exact (fromGood g495)
  · exact (fromGood g496)
  · exact (fromGood g498)
  · exact (fromGood g500)
  · exact (fromGood g502)
  · exact (fromGood g503)
  · exact (fromGood g505)
  · exact (fromGood g507)
  · exact (fromGood g509)
  · exact (fromGood g510)
  · exact (fromGood g512)
  · exact (fromGood g514)
  · exact (fromGood g516)
  · exact (fromGood g518)
  · exact (fromGood g520)
  · exact (fromGood g523)
  · exact (fromGood g525)
  · exact (fromGood g527)
  · exact (fromGood g529)
  · exact (fromGood g531)
  · exact (fromGood g533)
  · exact (fromGood g536)
  · exact (fromGood g538)
  · exact s567
end Level4
theorem residual35 {D : Dag} (live : StrictLive 21 D) (sem : sem_Comp 21 adj D) :
    35+Bzero 21 D ≤ D.length := by
  obtain ⟨i,sub⟩ := covered live sem
  -- The cap-six table contains only positive Good certificates.
  have good (j : Fin 197) : Good adj 6 (zone j) := by
    fin_cases j
    · exact Level6.g3
    · exact Level6.g4
    · exact Level6.g5
    · exact Level6.g6
    · exact Level6.g7
    · exact Level6.g8
    · exact Level6.g9
    · exact Level6.g10
    · exact Level6.g11
    · exact Level6.g12
    · exact Level6.g13
    · exact Level6.g14
    · exact Level6.g15
    · exact Level6.g16
    · exact Level6.g17
    · exact Level6.g18
    · exact Level6.g19
    · exact Level6.g20
    · exact Level6.g21
    · exact Level6.g22
    · exact Level6.g23
    · exact Level6.g24
    · exact Level6.g25
    · exact Level6.g26
    · exact Level6.g27
    · exact Level6.g28
    · exact Level6.g29
    · exact Level6.g30
    · exact Level6.g31
    · exact Level6.g32
    · exact Level6.g33
    · exact Level6.g34
    · exact Level6.g35
    · exact Level6.g36
    · exact Level6.g37
    · exact Level6.g38
    · exact Level6.g39
    · exact Level6.g40
    · exact Level6.g41
    · exact Level6.g42
    · exact Level6.g43
    · exact Level6.g44
    · exact Level6.g45
    · exact Level6.g46
    · exact Level6.g47
    · exact Level6.g48
    · exact Level6.g49
    · exact Level6.g50
    · exact Level6.g51
    · exact Level6.g52
    · exact Level6.g53
    · exact Level6.g54
    · exact Level6.g55
    · exact Level6.g56
    · exact Level6.g57
    · exact Level6.g58
    · exact Level6.g59
    · exact Level6.g60
    · exact Level6.g61
    · exact Level6.g62
    · exact Level6.g63
    · exact Level6.g64
    · exact Level6.g65
    · exact Level6.g66
    · exact Level6.g67
    · exact Level6.g68
    · exact Level6.g69
    · exact Level6.g70
    · exact Level6.g71
    · exact Level6.g72
    · exact Level6.g73
    · exact Level6.g74
    · exact Level6.g75
    · exact Level6.g76
    · exact Level6.g77
    · exact Level6.g78
    · exact Level6.g79
    · exact Level6.g80
    · exact Level6.g81
    · exact Level6.g82
    · exact Level6.g83
    · exact Level6.g84
    · exact Level6.g85
    · exact Level6.g86
    · exact Level6.g87
    · exact Level6.g88
    · exact Level6.g89
    · exact Level6.g90
    · exact Level6.g91
    · exact Level6.g92
    · exact Level6.g93
    · exact Level6.g94
    · exact Level6.g95
    · exact Level6.g96
    · exact Level6.g97
    · exact Level6.g98
    · exact Level6.g99
    · exact Level6.g100
    · exact Level6.g101
    · exact Level6.g102
    · exact Level6.g103
    · exact Level6.g104
    · exact Level6.g105
    · exact Level6.g106
    · exact Level6.g107
    · exact Level6.g108
    · exact Level6.g109
    · exact Level6.g110
    · exact Level6.g111
    · exact Level6.g112
    · exact Level6.g113
    · exact Level6.g114
    · exact Level6.g115
    · exact Level6.g116
    · exact Level6.g117
    · exact Level6.g118
    · exact Level6.g119
    · exact Level6.g120
    · exact Level6.g121
    · exact Level6.g122
    · exact Level6.g123
    · exact Level6.g124
    · exact Level6.g125
    · exact Level6.g126
    · exact Level6.g127
    · exact Level6.g128
    · exact Level6.g129
    · exact Level6.g130
    · exact Level6.g131
    · exact Level6.g132
    · exact Level6.g133
    · exact Level6.g134
    · exact Level6.g135
    · exact Level6.g136
    · exact Level6.g137
    · exact Level6.g138
    · exact Level6.g139
    · exact Level6.g140
    · exact Level6.g141
    · exact Level6.g142
    · exact Level6.g143
    · exact Level6.g144
    · exact Level6.g145
    · exact Level6.g146
    · exact Level6.g147
    · exact Level6.g148
    · exact Level6.g149
    · exact Level6.g150
    · exact Level6.g151
    · exact Level6.g152
    · exact Level6.g153
    · exact Level6.g154
    · exact Level6.g155
    · exact Level6.g156
    · exact Level6.g157
    · exact Level6.g158
    · exact Level6.g159
    · exact Level6.g160
    · exact Level6.g161
    · exact Level6.g162
    · exact Level6.g163
    · exact Level6.g164
    · exact Level6.g165
    · exact Level6.g166
    · exact Level6.g167
    · exact Level6.g168
    · exact Level6.g169
    · exact Level6.g170
    · exact Level6.g171
    · exact Level6.g172
    · exact Level6.g173
    · exact Level6.g174
    · exact Level6.g175
    · exact Level6.g176
    · exact Level6.g177
    · exact Level6.g178
    · exact Level6.g179
    · exact Level6.g180
    · exact Level6.g181
    · exact Level6.g182
    · exact Level6.g183
    · exact Level6.g184
    · exact Level6.g185
    · exact Level6.g186
    · exact Level6.g187
    · exact Level6.g188
    · exact Level6.g189
    · exact Level6.g190
    · exact Level6.g191
    · exact Level6.g192
    · exact Level6.g193
    · exact Level6.g194
    · exact Level6.g195
    · exact Level6.g196
    · exact Level6.g197
    · exact Level6.g198
    · exact Level6.g201
  have h := panelBound graph live sem sub (good i)
  omega
theorem residual37 {D : Dag} (live : StrictLive 21 D) (sem : sem_Comp 21 adj D) :
    37 ≤ D.length := by
  by_contra! small
  have base := residual35 live sem
  obtain ⟨i,sub⟩ := covered live sem
  have one : Bzero 21 D ≤ 1 := by omega
  rcases Level5.rootsSafe i D live sem sub one with five|done
  · have zero : Bzero 21 D ≤ 0 := by omega
    rcases Level4.rootsSafe i D live sem sub zero with four|done <;> omega
  · omega
end Minor21
end PEqualNP.Outside.L_meta_9792.GeneralPanel
