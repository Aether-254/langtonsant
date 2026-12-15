import HairpinRates

/-! ### HairpinSeeds -/
/-!
# The eight reflected witnesses

Once the backward stream is proved, the reflected witness of the
swapped pair supplies the entire forward stream on the same state.
This avoids treating finite trace agreement as an infinite certificate.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open TimeReversal Onset Onset.Cost Plate

def Tagged (s : State) (i j : Nat) :=
  Bridge s 3 ∧ Cycle (run s 3) i ∧ Cycle (reverseC s) j

variable {i j m r : Nat} {s : State}

theorem own (h : (i,j) ∈ exceptions) :
    reverseC (seed i j).toState=start (fun p => decide (p ∈ stock i j)) := by
  let B := (seed i j).toState.board
  have hb : B (0,0)=true := decide_eq_true List.mem_cons_self
  have he : flip B (0,0)=(fun p => decide (p ∈ stock i j)) := by
    funext p
    by_cases hp : p=(0,0)
    · subst p
      have hx : (0,0) ∉ stock i j := (List.nodup_cons.mp (rate h).1).1
      rw [flip_same,hb,decide_eq_false hx]
      rfl
    · rw [flip_other _ hp]
      change decide (p ∈ (0,0)::stock i j)=_
      simp [hp]
  change State.mk (flip B (0,0)) (0,0) (oppositeC (turn (B (0,0)) .west))=_
  rw [hb,he]
  rfl

theorem reversed_seed (h : (i,j) ∈ exceptions) :
    Cycle (reverseC (seed i j).toState) j := by
  rw [own h]
  apply (centered (d:=.north) (valid h).2.1 rfl rfl).mpr
  intro p hp
  change decide (p ∈ stock i j)=true ↔ p ∈ fore j
  rw [decide_eq_true_iff,stock,List.mem_cons,List.mem_append]
  have hm := active_bound h hp
  constructor
  · rintro (e|a|b)
    · subst p
      simp only [weight,foot] at hm
      omega
    · exact a
    · have := low_bound h _ b
      omega
  · exact fun he => Or.inr (Or.inl he)

theorem tagged (h : (i,j) ∈ exceptions) : Tagged (seed i j).toState i j := by
  have hv := valid h
  let s := (seed i j).toState
  have hb : Cycle (reverseC s) j := reversed_seed h
  have hf : Cycle (run s 3) i := by
    have he : run s 3=pose .south shift (reverseC (seed j i).toState) := by
      have hh := congrArg reverseC (reflected h)
      unfold returning at hh
      rwa [reverseC_involutive,reverse_pose] at hh
    rw [he]
    exact (reversed_seed (swapped h)).pose_cycle _ _
  have a : (reverseC s).dir=.north := by
    unfold s;rw [own h];rfl
  have b : (run s 3).dir=.south := by
    have hh := congrArg reverseC (reflected h)
    unfold returning at hh
    rw [reverseC_involutive,reverse_pose,own (swapped h)] at hh
    unfold s;rw [hh];rfl
  have wb := law hv.2.1 hb
  have wf := law hv.1 hf
  rw [a] at wb
  rw [b,hv.2.2.2.1] at wf
  exact ⟨⟨tail_of_cycle wb hb (Nat.le_of_lt hv.2.1),tail_of_cycle wf hf (Nat.le_of_lt hv.1),
    _,wb,wf⟩,hf,hb⟩

theorem fits_pose (d : Direction) (p : Point) (h : Fits s m r) :
    Fits (pose d p s) m r := by
  obtain ⟨l,⟨hl,hr⟩,hb⟩ := h
  refine ⟨l.map (world d p),⟨by rwa [List.length_map],?_⟩,?_⟩
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    exact ((world_iso d p).near _ _ _).mpr (hr x hx)
  · intro q hq
    obtain ⟨x,rfl⟩ : ∃ x, world d p x=q :=
      ⟨rotatePoint (inverseRotation d) (subPoint q p),by
        rw [world,inverse_rotatePoint,addPoint_subPoint]⟩
    rw [world_board] at hq
    exact List.mem_map.mpr ⟨x,hb _ hq,rfl⟩

theorem fits_start (h : (i,j) ∈ exceptions) (hm : (cost i j).1≤m) (hr : (cost i j).2≤r) :
    Fits (seed i j).toState m r :=
  ⟨dots i j,(within_iff (rate h).2 _ _).mpr ⟨hm,hr⟩,fun _ he => of_decide_eq_true he⟩

theorem fits_end (h : (i,j) ∈ exceptions) (hm : (cost j i).1≤m) (hr : (cost j i).2≤r) :
    Fits (returning (seed i j).toState 3) m r := by
  rw [reflected h]
  exact fits_pose _ _ (fits_start (swapped h) hm hr)

end LangtonsAnt.Bilateral.Hairpin

/-! ### HairpinLower -/
/-!
# Recovering every obligatory black site on both sides

A shortest bridge must use the middle turns right, left. Consequently
the two touched middle cells in the normalized board have prescribed
opposite colors. Neither can coincide with the lower mandatory mask.
The swapped pair gives the other endpoint's lower bound.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open TimeReversal Onset Onset.Cost Plate

variable {s : State} {B : Board} {i j m r : Nat}

abbrev Middle (B : Board) :=
  Course B (roll [true,false]) (run (post B) 2)

theorem middle_bits (h : Middle B) : B gate=false ∧ B foot=true := by
  have a := h.sites gate (by unfold Box Near gate;decide) (by decide)
  have b := h.sites foot (by unfold Box Near foot;decide) (by decide)
  exact ⟨a.symm.trans (by decide),b.symm.trans (by decide)⟩

theorem forced_low (hx : (i,j) ∈ exceptions) (hc : Chart s 2 i j B) (ht : Middle B)
    {p : Point} (hp : p ∈ low i) : B p=true := by
  have ha := low_bound hx p hp
  have hg : p ≠ gate := by intro h;rw [h] at ha;simp [weight,gate] at ha
  have hf : p ≠ foot := by intro h;rw [h] at ha;simp [weight,foot] at ha
  have hw : subPoint p shift ∈ film i .south := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rw [subPoint_addPoint]
    exact hq
  have hpos : (run (post B) 2).pos=shift := ht.pos
  have hdir : (run (post B) 2).dir=.south := ht.dir
  have hi := (valid hx).1
  have he := (centered_at hi).mp hc.forward p
  rw [hpos,hdir] at he
  have hb := (he (film_active hi hw)).mpr hw
  have hm : (step (post B)).pos=foot := by
    change move gate (turn (B gate) .south)=_
    rw [(middle_bits ht).1]
    rfl
  change flip (flip B gate) (step (post B)).pos p=true at hb
  rwa [hm,flip_other _ hf,flip_other _ hg] at hb

theorem forced_stock (hx : (i,j) ∈ exceptions) (hc : Chart s 2 i j B) (ht : Middle B)
    (p : Point) (hp : p ∈ stock i j) : B p=true := by
  rw [stock,List.mem_cons,List.mem_append] at hp
  rcases hp with rfl|h|h
  · exact (middle_bits ht).2
  · have hj := (valid hx).2.1
    exact ((centered (d:=.north) hj rfl rfl).mp hc.backward p (film_active hj h)).mpr h
  · exact forced_low hx hc ht h

theorem obligatory (hx : (i,j) ∈ exceptions) (hc : Chart s 2 i j B) (ht : Middle B)
    (p : Point) (hp : p ∈ dots i j) : (reverseC (start B)).board p=true := by
  change flip B (0,0) p=true
  by_cases he : p=(0,0)
  · subst p
    have hh : B (0,0)=certifiedColor j := hc.backward 0
    rw [flip_same,hh,(valid hx).2.2.2.2.2.1]
    rfl
  · rw [flip_other _ he]
    exact forced_stock hx hc ht p ((List.mem_cons.mp hp).resolve_left he)

theorem acquire (h : Bridge s 3) : ∃ i j, (i,j) ∈ exceptions ∧ Tagged s i j := by
  obtain ⟨a,b,B,hx,hc,_⟩ := at_three h
  obtain ⟨d,p,he,hg⟩ := hc.pose
  exact ⟨a,b,hx,h,by rw [hg];exact hc.forward.pose_cycle d p,
    by rw [he];exact hc.backward.pose_cycle d p⟩

theorem recover (hi : i<104) (hj : j<104) (h : Tagged s i j) :
    (i,j) ∈ exceptions ∧ ∃ B, Chart s 2 i j B ∧ Middle B := by
  obtain ⟨a,b,B,hx,hc,ht⟩ := at_three h.1
  obtain ⟨d,p,he,hg⟩ := hc.pose
  have hf := h.2.1
  have hb := h.2.2
  rw [hg] at hf
  rw [he] at hb
  have h₁ := hf.residue (hc.forward.pose_cycle d p)
  have h₂ := hb.residue (hc.backward.pose_cycle d p)
  have ha := (valid hx).1
  have hbj := (valid hx).2.1
  have ea : a=i := by omega
  have eb : b=j := by omega
  subst a b
  exact ⟨hx,B,hc,ht⟩

theorem minimum (hi : i<104) (hj : j<104) (h : Tagged s i j) (hm : Fits s m r) :
    (cost i j).1≤m ∧ (cost i j).2≤r := by
  obtain ⟨hx,B,hc,ht⟩ := recover hi hj h
  obtain ⟨d,p,he,_⟩ := hc.pose
  have es : s=pose d p (reverseC (start B)) :=
    (reverseC_involutive s).symm.trans ((congrArg reverseC he).trans (reverse_pose _ _ _))
  have ep : s.pos=world d p (0,0) := congrArg State.pos es
  apply (within_iff (rate hx).2 m r).mp
  refine fit_lower (world_iso _ _) ep (rate hx).1 ?_ hm
  intro q hq
  rw [es,world_board]
  exact obligatory hx hc ht q hq

theorem mirror_tag (h : Tagged s i j) : Tagged (returning s 3) j i := by
  have ht : reverseC (returning s 3)=run s 3 := reverseC_involutive _
  have hu : run (returning s 3) 3=reverseC s := reverse_after s 3
  obtain ⟨⟨a,b,v,hv,hw⟩,hf,hb⟩ := h
  unfold Tagged Bridge
  rw [ht,hu]
  exact ⟨⟨b,a,v,hw,hv⟩,hb,hf⟩

end LangtonsAnt.Bilateral.Hairpin

/-! ### HairpinBudget -/
/-!
# Exact endpoint budgets for three-edge hairpins

The endpoint measurements refer to s and reverseC (run s 3),
respectively. They are the states obtained by looking into the
bridge from the two ends. Each pair of outward phases fixes the
exact least budgets at both ends, attained by the same witness.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open TimeReversal Onset Onset.Cost Plate

variable {s : State} {i j : Nat}

theorem known_iff (hi : i<104) (hj : j<104) :
    (∃ s : State, FiniteSupport s.board ∧ Tagged s i j) ↔ (i,j) ∈ exceptions := by
  constructor
  · rintro ⟨_,_,h⟩
    exact (recover hi hj h).1
  · intro h
    exact ⟨_,(seed i j).finiteSupport,tagged h⟩

theorem quote_iff (hi : i<104) (hj : j<104) (m r M R : Nat) :
    (∃ s : State, FiniteSupport s.board ∧ Tagged s i j ∧
      Fits s m r ∧ Fits (returning s 3) M R) ↔
    (i,j) ∈ exceptions ∧
    ((cost i j).1≤m ∧ (cost i j).2≤r) ∧ ((cost j i).1≤M ∧ (cost j i).2≤R) := by
  constructor
  · rintro ⟨_,_,h,h₁,h₂⟩
    exact ⟨(recover hi hj h).1,minimum hi hj h h₁,minimum hj hi (mirror_tag h) h₂⟩
  · rintro ⟨h,⟨hm,hr⟩,hM,hR⟩
    exact ⟨_,(seed i j).finiteSupport,tagged h,fits_start h hm hr,fits_end h hM hR⟩

def Choice (m r M R : Nat) :=
  (34≤m ∧ 7≤r ∧ 34≤M ∧ 7≤R) ∨
  (35≤m ∧ 6≤r ∧ 35≤M ∧ 7≤R) ∨
  (35≤m ∧ 7≤r ∧ 35≤M ∧ 6≤R)

instance (m r M R : Nat) : Decidable (Choice m r M R) := by unfold Choice;infer_instance

theorem cheap : ∀ a ∈ exceptions,
    Choice (cost a.1 a.2).1 (cost a.1 a.2).2 (cost a.2 a.1).1 (cost a.2 a.1).2 := by
  decide +kernel

theorem double (m r M R : Nat) :
    (∃ s : State, FiniteSupport s.board ∧ Bridge s 3 ∧
      Fits s m r ∧ Fits (returning s 3) M R) ↔ Choice m r M R := by
  constructor
  · rintro ⟨s,_,h,hl,hr⟩
    obtain ⟨i,j,hx,ha⟩ := acquire h
    have hi := (valid hx).1
    have hj := (valid hx).2.1
    have u := minimum hi hj ha hl
    have v := minimum hj hi (mirror_tag ha) hr
    have w : Choice (cost i j).1 (cost i j).2 (cost j i).1 (cost j i).2 := cheap _ hx
    unfold Choice at w ⊢
    omega
  · intro h
    have witness : ∀ i j, (i,j) ∈ exceptions →
        (cost i j).1≤m → (cost i j).2≤r → (cost j i).1≤M → (cost j i).2≤R →
        ∃ s : State, FiniteSupport s.board ∧ Bridge s 3 ∧
          Fits s m r ∧ Fits (returning s 3) M R :=
      fun i j h a b c d => ⟨_,(seed i j).finiteSupport,(tagged h).1,
        fits_start h a b,fits_end h c d⟩
    rcases h with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩
    · exact witness 67 97 (by decide) a b c d
    · exact witness 7 67 (by decide) a b c d
    · exact witness 67 7 (by decide) a b c d

theorem single (m r : Nat) :
    (∃ s : State, FiniteSupport s.board ∧ Bridge s 3 ∧ Fits s m r) ↔
      34≤m ∧ 6≤r ∧ 41≤m+r := by
  constructor
  · rintro ⟨s,_,h,hl⟩
    obtain ⟨i,j,hx,ha⟩ := acquire h
    have u := minimum (valid hx).1 (valid hx).2.1 ha hl
    have w : Choice (cost i j).1 (cost i j).2 (cost j i).1 (cost j i).2 := cheap _ hx
    unfold Choice at w
    omega
  · intro h
    obtain ⟨s,hf,hb,hl,_⟩ := (double m r 35 7).mpr (by unfold Choice;omega)
    exact ⟨s,hf,hb,hl⟩

end LangtonsAnt.Bilateral.Hairpin

/-! ### HairpinTiming -/
/-!
# The two first clocks for every shortest bridge

In both directions the physical onset must be three, even if the
definition allows any positive period. The canonical onsets encode
the ordered pair of phases injectively on the residual list.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open TimeReversal Onset Onset.Cost Plate

variable {s : State} {n i j : Nat}

theorem strict_onset (h : Bridge s (n+1)) (lo : ∀ t, ¬Bridge t n) :
    Physical s (n+1) := by
  have h₁ := h.2.1
  rw [run_succ] at h₁
  obtain ⟨_,_,hp,_,_⟩ := critical (first_forward h lo) h₁
  obtain ⟨v,_,hv⟩ := h.2.2
  constructor
  · refine ⟨104,v,by decide,?_⟩
    intro k hk
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_assoc,run_add s (n+1),run_add s (n+1)]
    exact hv u (Nat.zero_le _)
  · intro t q hq w hw
    apply Nat.le_of_not_gt
    intro ht
    have hf : HighwayFrom (run s n) 0 q w := by
      intro k _
      rw [← run_add,← run_add,← Nat.add_assoc]
      exact hw _ (by omega)
    have := hp.2 0 q hq w hf
    omega

theorem first_phase (h : Bridge s 3) (hi : 0<i) (hi' : i<104) (hc : Cycle (run s 3) i) :
    Physical s 3 ∧ Canonical s (107-i) := by
  have hp := strict_onset (n:=2) h two
  obtain ⟨w,_,hw⟩ := h.2.2
  have hl : HighwayFrom s 3 104 w := by
    intro k hk
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_assoc,run_add s 3,run_add s 3]
    exact hw u (Nat.zero_le _)
  refine ⟨hp,canonical_earliest hp (v:=w) ⟨fun k hk => hl k (by omega),?_⟩ (by omega)⟩
  intro k
  rw [show 107-i+k=3+(104-i+k) by omega,← read_after,hc,standardColor_eq_certifiedColor]
  unfold certifiedColor
  rw [show (i+(104-i+k))%104=k%104 by omega]

theorem indices : ∀ a ∈ exceptions, 0<a.1 ∧ 0<a.2 := by decide

theorem clocks (hx : (i,j) ∈ exceptions) (h : Tagged s i j) :
    (Physical s 3 ∧ Canonical s (107-i)) ∧
    (Physical (returning s 3) 3 ∧ Canonical (returning s 3) (107-j)) := by
  have ht := mirror_tag h
  have h₁ : 0<i ∧ 0<j := indices _ hx
  exact ⟨first_phase h.1 h₁.1 (valid hx).1 h.2.1,first_phase ht.1 h₁.2 (valid hx).2.1 ht.2.1⟩

theorem canonical_eq {x y : Nat} (h : Canonical s x) (g : Canonical s y) : x=y := by
  obtain ⟨v,hv⟩ := h.1
  obtain ⟨w,hw⟩ := g.1
  exact Nat.le_antisymm (h.2 _ _ hw) (g.2 _ _ hv)

/-- Sharp simultaneous first clocks and both endpoint budgets. -/
theorem negotiated (x y m r M R : Nat) :
    (∃ s : State, FiniteSupport s.board ∧ Bridge s 3 ∧
      Canonical s x ∧ Canonical (returning s 3) y ∧
      Fits s m r ∧ Fits (returning s 3) M R) ↔
    ∃ a ∈ exceptions, x=107-a.1 ∧ y=107-a.2 ∧
      ((cost a.1 a.2).1≤m ∧ (cost a.1 a.2).2≤r) ∧
      ((cost a.2 a.1).1≤M ∧ (cost a.2 a.1).2≤R) := by
  constructor
  · rintro ⟨s,_,h,hx,hy,hl,hr⟩
    obtain ⟨i,j,hp,ha⟩ := acquire h
    obtain ⟨⟨_,hf⟩,_,hb⟩ := clocks hp ha
    have hi := (valid hp).1
    have hj := (valid hp).2.1
    exact ⟨(i,j),hp,canonical_eq hx hf,canonical_eq hy hb,
      minimum hi hj ha hl,minimum hj hi (mirror_tag ha) hr⟩
  · rintro ⟨⟨i,j⟩,hp,rfl,rfl,⟨hm,hr⟩,hM,hR⟩
    have ha := tagged hp
    obtain ⟨⟨_,hf⟩,_,hb⟩ := clocks hp ha
    exact ⟨_,(seed i j).finiteSupport,ha.1,hf,hb,
      fits_start hp hm hr,fits_end hp hM hR⟩

end LangtonsAnt.Bilateral.Hairpin
