import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_7870.Rows
abbrev V := Fin 13
abbrev W := Fin 26
abbrev pt (p : V) : W := Fin.castAdd 13 p
abbrev ln (l : V) : W := Fin.natAdd 13 l
def offs : Finset V := {0,1,3,9}
def Inc (p l : V) : Prop := ∃ a ∈ offs, p = l+a
instance (p l : V) : Decidable (Inc p l) := by unfold Inc; infer_instance
def Avoid (S : Finset V) (l : V) := ∀ p ∈ S, ¬ Inc p l
instance (S : Finset V) (l : V) : Decidable (Avoid S l) := by unfold Avoid; infer_instance
def Closed (S : Finset V) := ∀ p ∉ S, ∃ l, Avoid S l ∧ Inc p l
def frame (S : Finset V) (i : W) : Bool :=
  decide ((∃ p ∈ S, i=pt p) ∨ ∃ l, i=ln l ∧ Avoid S l)
def pos (p l : V) (i : W) : Bool := decide (i=pt p ∨ i=ln l)
theorem parts : ∀ i : W, (∃ p, i=pt p) ∨ ∃ l, i=ln l := by decide
theorem disj : ∀ p l : V, pt p ≠ ln l := by decide
theorem pp : ∀ p q : V, pt p=pt q → p=q := by decide
theorem ll : ∀ p q : V, ln p=ln q → p=q := by decide

theorem frame_pt (S : Finset V) (p : V) : frame S (pt p)=true ↔ p∈S := by
  simp only [frame,decide_eq_true_eq]
  constructor
  · rintro (⟨q,hq,e⟩|⟨l,e,_⟩)
    · exact (pp _ _ e) ▸ hq
    · exact (disj _ _ e).elim
  · exact fun h => Or.inl ⟨p,h,rfl⟩
theorem frame_ln (S : Finset V) (l : V) : frame S (ln l)=true ↔ Avoid S l := by
  simp only [frame,decide_eq_true_eq]
  constructor
  · rintro (⟨p,_,e⟩|⟨k,e,h⟩)
    · exact (disj _ _ e.symm).elim
    · exact (ll _ _ e) ▸ h
  · exact fun h => Or.inr ⟨l,rfl,h⟩

def Kind (u : Finset V) := Closed u ∧ ((∃ l, ∀ x∈u, Inc x l) ∨ ∃ p, ∀ l, Avoid u l → Inc p l)
instance (u : Finset V) : Decidable (Kind u) := by unfold Kind Closed; infer_instance
def points (q : ℕ) : Finset V := Finset.univ.filter fun p => q.testBit p.val
def pack (A : Finset V) : ℕ := ∑ p∈A, 2^p.val
def pool : Finset ℕ := ([0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 16, 17, 18, 20, 22, 24, 32, 33, 34, 36, 40, 44, 48, 49, 64, 65, 66, 68, 72, 80, 88, 96, 98, 128, 129, 130, 132, 136, 144, 145, 160, 161, 176, 192, 196, 207, 256, 257, 258, 260, 261, 264, 272, 288, 290, 320, 322, 349, 352, 384, 392, 414, 467, 512, 513, 514, 515, 516, 520, 521, 522, 528, 544, 576, 580, 629, 640, 644, 698, 704, 768, 784, 828, 873, 934, 1024, 1025, 1026, 1028, 1030, 1032, 1040, 1042, 1044, 1056, 1088, 1089, 1133, 1152, 1160, 1191, 1258, 1280, 1288, 1337, 1396, 1408, 1536, 1565, 1568, 1656, 1746, 1829, 1868, 1873, 1917, 1923, 2048, 2049, 2050, 2052, 2056, 2060, 2064, 2080, 2084, 2088, 2112, 2113, 2135, 2176, 2178, 2205, 2266, 2304, 2320, 2331, 2382, 2439, 2505, 2516, 2527, 2560, 2576, 2599, 2674, 2792, 2816, 2977, 3072, 3073, 3130, 3136, 3312, 3363, 3492, 3658, 3717, 3736, 3746, 3834, 3846, 4007, 4096, 4097, 4098, 4100, 4101, 4104, 4112, 4120, 4128, 4160, 4168, 4176, 4199, 4224, 4226, 4270, 4329, 4352, 4353, 4356, 4410, 4532, 4608, 4640, 4662, 4691, 4764, 4878, 5010, 5032, 5054, 5057, 5120, 5152, 5163, 5198, 5261, 5315, 5348, 5359, 5395, 5584, 5632, 5777, 5954, 6099, 6144, 6146, 6195, 6260, 6272, 6441, 6624, 6677, 6726, 6753, 6775, 6793, 6984, 7145, 7193, 7316, 7434, 7472, 7483, 7492, 7668, 7692, 7837, 8014, 8191] : List ℕ).toFinset


end PEqualNP.Outside.L_meta_7870.Rows
namespace PEqualNP.Outside.L_meta_7870.FirstOrbit
abbrev G := Fin 6
abbrev V := Fin 26
abbrev R := Fin 236
abbrev P := Fin 273
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def rawRows : Array Nat := #[67100672,25018369,50036738,7962627,32972804,24444933,15925254,65945608,23871497,48889866,6815755,31850508,64790544,22839313,47742994,30679060,13631510,63701016,62480416,20529185,45678626,28385316,61358120,27263020,60301360,18350129,57860160,24166465,41058370,24256580,56770632,55615568,54526040,53502048,36700258,48619648,6668417,48332930,15016068,48513160,46440592,4489361,44130464,2179233,41951408,39903424,6299844,6291663,30138624,21610753,13336834,29565188,21037317,30032136,29925648,25780512,8978722,21160256,4358466,20971869,16802144,12706176,12599688,12583326,4227539,60277248,18203137,43221506,1147395,26673668,59130376,17056265,42074634,60064272,59851296,51561024,17957444,17826421,42320512,8716932,41943738,33604288,25412352,25199376,25166652,16794473,8455078,53453824,19760129,36406274,19342340,2294790,53347336,51160080,34112530,17048596,53027872,52601920,18908225,18875501,36021376,35914888,2163879,35652842,17540352,17433864,17302841,16786804,107904,50824704,17040925,50398752,50333304,33588946,16844581,16910156,16811857,16779133,100227,39806976,6113281,39520258,5711876,38684680,4589580,39594000,35219488,1124388,34097192,38955072,5261377,5245015,38103168,37816450,4458653,37751002,4942080,4729104,4720923,4327758,4262279,4213193,4205012,4196831,35080704,34867728,1116711,34605682,33573608,215808,84897,34548736,855041,34081850,33696832,33565936,593187,77220,33689162,331397,33820312,33623714,33558266,200454,69543,12513280,3985409,12226562,11939844,3411973,11423752,10268688,9179160,12087328,3338304,2248776,1093712,3149927,10809472,10522754,10490030,2117865,9105664,577793,8532228,8917306,8401332,9884160,9458208,9441846,1086035,8655516,8524558,8426386,8410024,8393662,54209,3060736,2634784,2626603,2233422,2364557,2135235,2110692,2102511,562451,46544,431616,300689,169794,38867,1996800,1710082,1579059,1063028,292992,547113,31200,1317397,1186374,1071713,1055351,285321,154440,23529,793625,277652,662794,539952,531771,146756,15860,400908,269981,139086,8191]
def ends : Array (V × V) := #[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,14),(0,15),(0,16),(0,18),(0,19),(0,20),(0,21),(0,22),(0,24),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,15),(1,16),(1,17),(1,19),(1,20),(1,21),(1,22),(1,23),(1,25),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(2,13),(2,16),(2,17),(2,18),(2,20),(2,21),(2,22),(2,23),(2,24),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(3,14),(3,17),(3,18),(3,19),(3,21),(3,22),(3,23),(3,24),(3,25),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,12),(4,13),(4,15),(4,18),(4,19),(4,20),(4,22),(4,23),(4,24),(4,25),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(5,12),(5,13),(5,14),(5,16),(5,19),(5,20),(5,21),(5,23),(5,24),(5,25),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(6,13),(6,14),(6,15),(6,17),(6,20),(6,21),(6,22),(6,24),(6,25),(7,8),(7,9),(7,10),(7,11),(7,12),(7,13),(7,14),(7,15),(7,16),(7,18),(7,21),(7,22),(7,23),(7,25),(8,9),(8,10),(8,11),(8,12),(8,13),(8,14),(8,15),(8,16),(8,17),(8,19),(8,22),(8,23),(8,24),(9,10),(9,11),(9,12),(9,14),(9,15),(9,16),(9,17),(9,18),(9,20),(9,23),(9,24),(9,25),(10,11),(10,12),(10,13),(10,15),(10,16),(10,17),(10,18),(10,19),(10,21),(10,24),(10,25),(11,12),(11,13),(11,14),(11,16),(11,17),(11,18),(11,19),(11,20),(11,22),(11,25),(12,13),(12,14),(12,15),(12,17),(12,18),(12,19),(12,20),(12,21),(12,23),(13,14),(13,15),(13,16),(13,17),(13,18),(13,19),(13,20),(13,21),(13,22),(13,23),(13,24),(13,25),(14,15),(14,16),(14,17),(14,18),(14,19),(14,20),(14,21),(14,22),(14,23),(14,24),(14,25),(15,16),(15,17),(15,18),(15,19),(15,20),(15,21),(15,22),(15,23),(15,24),(15,25),(16,17),(16,18),(16,19),(16,20),(16,21),(16,22),(16,23),(16,24),(16,25),(17,18),(17,19),(17,20),(17,21),(17,22),(17,23),(17,24),(17,25),(18,19),(18,20),(18,21),(18,22),(18,23),(18,24),(18,25),(19,20),(19,21),(19,22),(19,23),(19,24),(19,25),(20,21),(20,22),(20,23),(20,24),(20,25),(21,22),(21,23),(21,24),(21,25),(22,23),(22,24),(22,25),(23,24),(23,25),(24,25)]
def pairIds : Array P := #[0,0,1,2,3,4,5,6,7,8,9,10,11,0,12,13,14,0,15,16,17,18,19,0,20,0,0,0,21,22,23,24,25,26,27,28,29,30,31,0,0,32,33,34,0,35,36,37,38,39,0,40,1,21,0,41,42,43,44,45,46,47,48,49,50,51,0,0,52,53,54,0,55,56,57,58,59,0,2,22,41,0,60,61,62,63,64,65,66,67,68,0,69,0,0,70,71,72,0,73,74,75,76,77,3,23,42,60,0,78,79,80,81,82,83,84,85,86,0,87,0,0,88,89,90,0,91,92,93,94,4,24,43,61,78,0,95,96,97,98,99,100,101,102,103,0,104,0,0,105,106,107,0,108,109,110,5,25,44,62,79,95,0,111,112,113,114,115,116,117,118,119,0,120,0,0,121,122,123,0,124,125,6,26,45,63,80,96,111,0,126,127,128,129,130,131,132,133,134,0,135,0,0,136,137,138,0,139,7,27,46,64,81,97,112,126,0,140,141,142,143,144,145,146,147,148,0,149,0,0,150,151,152,0,8,28,47,65,82,98,113,127,140,0,153,154,155,0,156,157,158,159,160,0,161,0,0,162,163,164,9,29,48,66,83,99,114,128,141,153,0,165,166,167,0,168,169,170,171,172,0,173,0,0,174,175,10,30,49,67,84,100,115,129,142,154,165,0,176,177,178,0,179,180,181,182,183,0,184,0,0,185,11,31,50,68,85,101,116,130,143,155,166,176,0,186,187,188,0,189,190,191,192,193,0,194,0,0,0,0,51,0,86,102,117,131,144,0,167,177,186,0,195,196,197,198,199,200,201,202,203,204,205,206,12,0,0,69,0,103,118,132,145,156,0,178,187,195,0,207,208,209,210,211,212,213,214,215,216,217,13,32,0,0,87,0,119,133,146,157,168,0,188,196,207,0,218,219,220,221,222,223,224,225,226,227,14,33,52,0,0,104,0,134,147,158,169,179,0,197,208,218,0,228,229,230,231,232,233,234,235,236,0,34,53,70,0,0,120,0,148,159,170,180,189,198,209,219,228,0,237,238,239,240,241,242,243,244,15,0,54,71,88,0,0,135,0,160,171,181,190,199,210,220,229,237,0,245,246,247,248,249,250,251,16,35,0,72,89,105,0,0,149,0,172,182,191,200,211,221,230,238,245,0,252,253,254,255,256,257,17,36,55,0,90,106,121,0,0,161,0,183,192,201,212,222,231,239,246,252,0,258,259,260,261,262,18,37,56,73,0,107,122,136,0,0,173,0,193,202,213,223,232,240,247,253,258,0,263,264,265,266,19,38,57,74,91,0,123,137,150,0,0,184,0,203,214,224,233,241,248,254,259,263,0,267,268,269,0,39,58,75,92,108,0,138,151,162,0,0,194,204,215,225,234,242,249,255,260,264,267,0,270,271,20,0,59,76,93,109,124,0,152,163,174,0,0,205,216,226,235,243,250,256,261,265,268,270,0,272,0,40,0,77,94,110,125,139,0,164,175,185,0,206,217,227,236,244,251,257,262,266,269,271,272,0]
def vertices (p : P) := ends[p.val]?.getD (0,0)
def bit (r : R) (v : V) := (rawRows[r.val]?.getD 0).testBit v.val
def hit (r : R) (p : P) := bit r (vertices p).1 || bit r (vertices p).2
end PEqualNP.Outside.L_meta_7870.FirstOrbit
namespace PEqualNP.Outside.L_meta_7870.FirstOrbit

def pointCode (r : R) : ℕ := (rawRows[r.val]?.getD 0)%8192
theorem pointMem : ∀ r : R,pointCode r∈Rows.pool := by decide +kernel
theorem pointInject : ∀ r s : R,pointCode r=pointCode s → r=s := by decide +kernel
theorem pointSurj : Rows.pool ⊆ Finset.univ.image pointCode := by decide +kernel
def pointEquiv : R ≃ ↥Rows.pool :=
  Equiv.ofBijective (fun r : R => ⟨pointCode r,pointMem r⟩) (by
    constructor
    · intro a b eq
      exact pointInject a b (congrArg Subtype.val eq)
    · intro a
      obtain ⟨b,_,h⟩ := Finset.mem_image.mp (pointSurj a.property)
      exact ⟨b,Subtype.ext h⟩)

theorem frameExact : ∀ (r : R) (v : V), bit r v=Rows.frame (Rows.points (pointCode r)) v := by
  decide +kernel

def col (v : V) : Finset R := Finset.univ.filter fun r => bit r v=true
def litRows (T : Finset V) : Finset R := T.biUnion col
def pairNo (a b : V) : P := pairIds[26*a.val+b.val]?.getD 0

theorem colSize : ∀ a : V,(col a).card=71 := by decide +kernel
theorem overlap : ∀ a b : V,a≠b → ((col a)∩(col b)).card≤25 := by decide +kernel
theorem identify : ∀ a b : V,a≠b → (col a∪col b).card≤128 →
    (vertices (pairNo a b)=(a,b) ∨ vertices (pairNo a b)=(b,a)) := by decide +kernel
theorem eligible : ∀ p : P,let e := vertices p
    108≤(col e.1∪col e.2).card ∧ (col e.1∪col e.2).card≤128 := by decide +kernel

theorem tripleLarge {a b c : V} (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    138≤((col a∪col b)∪col c).card := by
  have ab := Finset.card_union_add_card_inter (col a) (col b)
  have both := Finset.card_union_add_card_inter (col a∪col b) (col c)
  have sub : (col a∪col b)∩col c ⊆ (col a∩col c)∪(col b∩col c) := by
    intro x hx
    obtain ⟨hx,cc⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_union.mp hx with aa|bb
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨aa,cc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨bb,cc⟩)
  have sz := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have u := overlap _ _ hab
  have v := overlap _ _ hac
  have w := overlap _ _ hbc
  rw [colSize,colSize] at ab
  rw [colSize] at both
  omega

theorem col_sub {T : Finset V} {a : V} (h : a∈T) : col a ⊆ litRows T :=
  fun _ hx => Finset.mem_biUnion.mpr ⟨_,h,hx⟩

/-- At a 16-row cap, each first-selector bin has size at most 8·16 and at least 236−8·16. -/
theorem balancedSelector (T : Finset V) (low : 108≤(litRows T).card)
    (hi : (litRows T).card≤128) :
    ∃ p : P,T={(vertices p).1,(vertices p).2} ∧
      ∀ r, r∈litRows T ↔ hit r p=true := by
  classical
  by_cases ne : T.Nonempty
  · obtain ⟨a,ma⟩ := ne
    by_cases mb : ∃ b∈T,b≠a
    · obtain ⟨b,mb,ba⟩ := mb
      have e : T={a,b} := by
        apply Finset.Subset.antisymm
        · intro c mc
          by_contra outside
          have ca : c≠a := by intro h;apply outside;simp [h]
          have cb : c≠b := by intro h;apply outside;simp [h]
          have gt := tripleLarge ba.symm ca.symm cb.symm
          have incl : (col a∪col b)∪col c ⊆ litRows T :=
            Finset.union_subset (Finset.union_subset (col_sub ma) (col_sub mb)) (col_sub mc)
          have le := Finset.card_le_card incl
          omega
        · intro c hc
          simp only [Finset.mem_insert,Finset.mem_singleton] at hc
          rcases hc with rfl|rfl <;> assumption
      have l : litRows T=col a∪col b := by simp [litRows,e]
      obtain order|order := identify a b ba.symm (l ▸ hi)
      · refine ⟨pairNo a b,by simpa [order] using e,?_⟩
        intro r; simp [l,hit,order,col]
      · refine ⟨pairNo a b,by simpa [order,Finset.pair_comm] using e,?_⟩
        intro r; simp [l,hit,order,col,Bool.or_comm,or_comm]
    · have h : T={a} := by
        ext b
        simp only [Finset.mem_singleton]
        exact ⟨fun h => by by_contra n;exact mb ⟨b,h,n⟩,fun e=>e ▸ ma⟩
      simp [litRows,h,colSize] at low
  · have e := Finset.not_nonempty_iff_eq_empty.mp ne
    simp [e,litRows] at low
end PEqualNP.Outside.L_meta_7870.FirstOrbit
