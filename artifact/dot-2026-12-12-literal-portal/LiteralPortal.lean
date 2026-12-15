import LastPortal
import OnsetTable

/-!
# Last first visit of the literal 104-bit phase

Use the kernel-verified coordinate table of OnsetTable. Each pair
of predecessor digits below is just a proposed witness; the proof
checks its coordinates and the strict time inequality.
-/
namespace LangtonsAnt.Oblique.Clock.Literal
open Onset Chord Chord.Tripod

def bill (R : Nat) := if R%2=0 then 52*R-94 else 52*R-61

def corner (R : Nat) : Point :=
  (if R%2=0 then 1-(R:Int) else -(R:Int),-(R:Int))

private def phase (e : Nat) := if e=0 then 9 else 94
private def last (e k : Nat) := phase e+(k+2)*104

private def code (i : Nat) :=
  (0x78281204079780a00000000a04078282a180b8582a1807828120c47a292a944d8e872140d8d86a34178006a340d8d8721405a594a140da996200178980000000984a200b8584a200000000200b80000000b8582a14538582a000000142a00582812040002812984ba8800040180000006fb790a84
    >>> (9*i)) % 512
private def predPhase (i : Nat) := code i % 128
private def predAge (i : Nat) := code i / 128

private def Prior (i j h : Nat) : Prop :=
  j<i+h*104 ∧ rowX i=rowX j+2*h ∧ rowY i=rowY j+2*h

private instance (i j h : Nat) : Decidable (Prior i j h) := by
  unfold Prior
  infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem digits :
    (∀ e : Fin 2, rowX (phase e.val)=3-2*e.val ∧ rowY (phase e.val)=6-e.val ∧
      ∀ j : Fin 104, ∀ h : Fin 4, ¬Prior (phase e.val) j.val h.val) ∧
    (∀ i : Fin 104, ∀ e : Fin 2, ∀ r : Fin 3,
      phase e.val<i.val+r.val*104 →
      2*r.val+2≤rowX i.val+e.val → 2*r.val+6≤rowY i.val+e.val →
      predPhase i.val<104 ∧ predAge i.val≤r.val+2 ∧
      Prior i.val (predPhase i.val) (predAge i.val)) := by decide +kernel

private theorem limits {e : Nat} (he : e<2) :
    phase e<104 ∧ rowX (phase e)=3-2*e ∧ rowY (phase e)=6-e :=
  ⟨by unfold phase;split <;> decide,(digits.1 ⟨e,he⟩).1,(digits.1 ⟨e,he⟩).2.1⟩

private theorem unseen {e : Nat} (he : e<2) (k : Nat) :
    ¬Seen guide (last e k) (run guide (last e k)).pos := by
  obtain ⟨hp,hx,_⟩ := limits he
  rintro ⟨n,hn,hen⟩
  let j := n%104
  let m := n/104
  have hj : j<104 := by unfold j;omega
  have hm : j+m*104=n := by unfold j m;omega
  unfold last at hn hen
  rw [←hm,coordinate hj,coordinate hp] at hen
  simp only [Prod.mk.injEq] at hen
  have hl : k+2-m<4 := by omega
  apply (digits.1 ⟨e,he⟩).2.2 ⟨j,hj⟩ ⟨k+2-m,hl⟩
  change Prior (phase e) j (k+2-m)
  unfold Prior
  omega

private theorem covered {e : Nat} (he : e<2) (k : Nat) :
    Covered guide (6+e+2*k) (last e k+1) := by
  intro i hi
  obtain ⟨t,ht,hm⟩ :=
    exists_first_nat (fun t => (run guide t).pos=(run guide i).pos) ⟨i,rfl⟩
  refine ⟨t,?_,ht⟩
  apply Nat.lt_of_not_ge
  intro hl
  rw [←ht] at hi
  let j := t%104
  let m := t/104
  let r := m-(k+2)
  have hj : j<104 := by unfold j;omega
  have ht' : j+m*104=t := by unfold j m;omega
  have hx : rowX j≤6 := (phase_digits ⟨j,hj⟩).2
  rw [←ht',coordinate hj] at hi
  change Near (0,0) _ _ at hi
  simp only [Near,mag,Int.sub_zero] at hi
  unfold last at hl
  have hr : r<3 := by unfold r;omega
  have hd : phase e<j+r*104 := by unfold r;omega
  have ha : 2*r+2≤rowX j+e := by unfold r;omega
  have hb : 2*r+6≤rowY j+e := by unfold r;omega
  obtain ⟨hj',hc,hp⟩ := digits.2 ⟨j,hj⟩ ⟨e,he⟩ ⟨r,hr⟩ hd ha hb
  change predPhase j<104 at hj'
  change predAge j≤r+2 at hc
  change Prior j (predPhase j) (predAge j) at hp
  unfold Prior at hp
  have hke : predAge j≤m := by unfold r at hc;omega
  apply hm (predPhase j+(m-predAge j)*104) (by omega)
  refine Eq.trans ?_ ht
  rw [←ht',coordinate hj',coordinate hj]
  apply Prod.ext <;> omega

variable {R n K : Nat}

theorem profile (hr : 6≤R) :
    (run guide (bill R-1)).pos=corner R ∧
    ¬Seen guide (bill R-1) (corner R) ∧
    Covered guide R (bill R) := by
  let e := R%2
  let k := (R-6)/2
  have he : e<2 := by unfold e;omega
  have hk : R=6+e+2*k := by unfold e k;omega
  have hb : bill R=last e k+1 := by
    unfold bill last phase e
    split <;> omega
  obtain ⟨hp,hx,hy⟩ := limits he
  have hc : (run guide (bill R-1)).pos=corner R := by
    rw [hb,Nat.add_sub_cancel,last,coordinate hp,hx,hy]
    unfold corner
    have : e=R%2 := rfl
    split <;> apply Prod.ext <;> omega
  refine ⟨hc,?_,?_⟩
  · rw [←hc,hb,Nat.add_sub_cancel];exact unseen he k
  · rw [hb,hk];exact covered he k

theorem corner_near (hr : 6≤R) : Near guide.pos (corner R) R := by
  change Near (0,0) _ _
  unfold corner
  split <;> simp only [Near,mag,Int.sub_zero] <;> omega

theorem bill_lb (hr : 6≤R) : 218≤bill R := by unfold bill;split <;> omega

theorem coverage (hr : 6≤R) : Covered guide R n ↔ bill R≤n := by
  obtain ⟨hc,hu,hf⟩ := profile hr
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hn
    obtain ⟨i,hi,he⟩ := h (bill R-1) (hc.symm ▸ corner_near hr)
    exact hu ⟨i,by omega,he.trans hc⟩
  · intro h i hi
    obtain ⟨j,hj,he⟩ := hf i hi
    exact ⟨j,by omega,he⟩

theorem word (i : Nat) (hi : i<104) : highwayWord[i]?=some (readColor guide i) := by
  have hl : i<highwayWord.length := by rw [highwayWord_length];exact hi
  rw [guide,highwaySeed_exact_reads,certifiedColor,Nat.mod_eq_of_lt hi,List.getElem?_eq_getElem hl]
  rfl

theorem exact_deadline (hr : 6≤R) : deadline R 104 highwayWord=bill R := by
  have he (n : Nat) : deadline R 104 highwayWord≤n ↔ bill R≤n :=
    (deadline_iff (by decide) guide_highway word).trans (coverage hr)
  exact Nat.le_antisymm ((he _).mpr (Nat.le_refl _)) ((he _).mp (Nat.le_refl _))

#print axioms profile
#print axioms coverage
#print axioms exact_deadline
end LangtonsAnt.Oblique.Clock.Literal

/-!
# One relocated mark defeats every shorter prefix

The guide is the released 23-cell seed. Its cell (4,-4) is never
queried. Move only that mark to the last first visit of the R-box.
This preserves the exact count, starting point and initial heading.
-/
namespace LangtonsAnt.Oblique.Clock.Literal
open Onset Chord Chord.Tripod

def familiar (R : Nat) (f : FiniteState) : Prop :=
  f.black.Nodup ∧ f.black.length=23 ∧ f.pos=guide.pos ∧ f.dir=guide.dir ∧ Local f.toState R

def altered (R : Nat) : FiniteState :=
  ⟨corner R :: highwaySeed.black.erase (4,-4),(0,0),.north⟩

variable {R n K : Nat}

private theorem bounds :
    ∀ p ∈ highwaySeed.black, -2≤p.1 ∧ p.1≤6 ∧ -6≤p.2 ∧ p.2≤6 := by decide +kernel

theorem guide_local (hr : 6≤R) : Local guide R := by
  intro p h
  change decide (p∈highwaySeed.black)=true at h
  have hm : p∈highwaySeed.black := of_decide_eq_true h
  have := bounds p hm
  change Near (0,0) p R
  simp only [Near,mag,Int.sub_zero]
  omega

theorem reference (hr : 6≤R) : familiar R highwaySeed :=
  ⟨highwaySeed_distinct,highwaySeed_size,rfl,rfl,guide_local hr⟩

theorem absent (hr : 6≤R) : corner R∉highwaySeed.black := by
  intro he
  have h := (bounds _ he).1
  unfold corner at h
  split at h <;> omega

theorem different (R : Nat) (p : Point) :
    p∈(altered R).black ↔ p=corner R ∨ p≠(4,-4) ∧ p∈highwaySeed.black := by
  rw [altered]
  exact List.mem_cons.trans (or_congr_right highwaySeed_distinct.mem_erase_iff)

theorem altered_familiar (hr : 6≤R) : familiar R (altered R) := by
  have he : (highwaySeed.black.erase (4,-4)).Nodup ∧
      (highwaySeed.black.erase (4,-4)).length=22 := by decide +kernel
  refine ⟨List.nodup_cons.mpr ⟨?_,he.1⟩,?_,rfl,rfl,?_⟩
  · intro h
    exact absent hr (highwaySeed_distinct.mem_erase_iff.mp h).2
  · change (highwaySeed.black.erase (4,-4)).length+1=23
    rw [he.2]
  · intro p hp
    change decide (p∈(altered R).black)=true at hp
    have hm : p∈(altered R).black := of_decide_eq_true hp
    rcases (different R p).mp hm with h|⟨_,h⟩
    · subst p;exact corner_near hr
    · exact guide_local hr p (decide_eq_true h)

theorem unused (n : Nat) : (run guide n).pos≠(4,-4) := by
  have hm : n%104+(n/104)*104=n := by omega
  have hx : rowX (n%104)≤6 := (phase_digits ⟨n%104,by omega⟩).2
  have hp := coordinate (by omega : n%104<104) (n/104)
  rw [hm] at hp
  rw [hp]
  intro h
  have := (Prod.mk.inj h).1
  omega

theorem identical (hr : 6≤R) : Same guide (altered R).toState (bill R-1) := by
  apply (same_iff (by exact ⟨rfl,rfl⟩ : Footprint.Match guide (altered R).toState)).mpr
  intro i hi
  let p := (run guide i).pos
  have hc : p≠corner R := fun he => (profile hr).2.1 ⟨i,hi,he⟩
  change decide (p∈highwaySeed.black)=decide (p∈(altered R).black)
  have hp : p≠(4,-4) := unused i
  simp only [different,or_iff_right hc,and_iff_right hp]

theorem contrary (hr : 6≤R) : ¬Same guide (altered R).toState (bill R) := by
  intro h
  have hl := bill_lb hr
  have hc := (same_iff (by exact ⟨rfl,rfl⟩ :
    Footprint.Match guide (altered R).toState)).mp h (bill R-1) (by omega)
  rw [(profile hr).1] at hc
  change decide (corner R∈highwaySeed.black)=decide (corner R∈(altered R).black) at hc
  simp [different,absent hr] at hc

theorem disrupt (hr : 6≤R) (hk : 104+K<bill R) :
    ¬Within 0 K (altered R).toState := by
  rintro ⟨P,hp,h₁,v,h⟩
  have he := two_blocks (by decide) hp guide_highway h (by omega) (identical hr)
  exact contrary hr (fun j _ => he j)

theorem certain (hr : 6≤R) : Certain guide R n ↔ bill R≤n :=
  (certain_iff (guide_local hr)).trans (coverage hr)

private theorem guide_lag {t : State} (h : ∀ j, readColor guide j=readColor t j) :
    Lag 0 104 t := by
  apply reads_iff.mp
  intro i hi
  rw [←h,←h,guide_highway.reads_periodic hi]

theorem positive (hr : 6≤R) : Positive guide R 104 n ↔ bill R≤n := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hn
    obtain ⟨v,hv⟩ := h _ (altered_familiar hr).2.2.2.2 ((identical hr).shorten (by omega))
    have := bill_lb hr
    exact disrupt hr (by omega : 104+104<bill R) ⟨104,by decide,by decide,v,hv⟩
  · exact fun hn t ht he => guide_lag ((certain hr).mpr hn t ht he)

theorem canonical (hr : 6≤R) :
    (∀ t, Local t R → Same guide t n → ∃ v, StandardHighwayFrom t 0 v) ↔ bill R≤n := by
  constructor
  · intro h
    apply (positive hr).mp
    intro t ht he
    obtain ⟨v,hv⟩ := h t ht he
    exact ⟨v,hv.1⟩
  · intro hn t ht he
    have hx := (certain hr).mpr hn t ht he
    obtain ⟨v,hv⟩ := guide_lag hx
    exact ⟨v,hv,fun j => by rw [Nat.zero_add,←hx,guide_reads]⟩

theorem family (hr : 6≤R) (hk : 104≤K) (hl : 104+K<bill R) :
    (∀ t, Local t R → Same guide t n → Within 0 K t) ↔ bill R≤n := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hn
    exact disrupt hr hl (h _ (altered_familiar hr).2.2.2.2 ((identical hr).shorten (by omega)))
  · exact fun hn t ht he => ⟨104,by decide,hk,(positive hr).mpr hn t ht he⟩

theorem fixed_count (hr : 6≤R) (hk : 104≤K) (hl : 104+K<bill R) :
    (∀ f : FiniteState, familiar R f → Same guide f.toState n → Within 0 K f.toState)
      ↔ bill R≤n := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hn
    exact disrupt hr hl (h _ (altered_familiar hr) ((identical hr).shorten (by omega)))
  · exact fun hn f hf => (family hr hk hl).mpr hn _ hf.2.2.2.2

#print axioms guide_local
#print axioms reference
#print axioms altered_familiar
#print axioms unused
#print axioms identical
#print axioms contrary
#print axioms disrupt
#print axioms certain
#print axioms positive
#print axioms canonical
#print axioms family
#print axioms fixed_count
end LangtonsAnt.Oblique.Clock.Literal
