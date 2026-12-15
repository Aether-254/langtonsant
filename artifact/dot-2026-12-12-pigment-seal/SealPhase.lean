import SealTrack
import SealBadge

/-!
# The seal identifies the phase as well as the pose

Matching the live board in the correct pose gives the canonical
phase-two read sequence. Any two seals on one orbit must therefore
be congruent in time modulo 104, even if found in different searches.
-/
namespace LangtonsAnt.Pigment.Seal
open Fourteen
set_option maxHeartbeats 0
variable {s u : State} {n m : Nat}

theorem align (hs : EventuallyStandard s) :
    ∃ (r : Direction) (T : Nat), Track (run (rotateState r s) T) := by
  obtain ⟨T,v,_,h⟩ := hs
  let r := (inverseRotation (run s (T+2)).dir).right
  refine ⟨r,T+2,?_,?_⟩
  · rw [rotate_run]
    change rotateDir r (run s (T+2)).dir=.east
    unfold r
    cases (run s (T+2)).dir <;> rfl
  intro i
  rw [rotate_run,rotate_readColor]
  have he := h.2 (2+i)
  rw [standardColor_eq_certifiedColor] at he
  change readColor (run s (T+2)) i=certifiedColor (i+2)
  unfold readColor at he ⊢
  rw [←run_add,Nat.add_assoc,Nat.add_comm i 2]
  exact he

theorem reference (p : Point) : ∃ u : State, u.pos=p ∧ Track u := by
  have std : EventuallyStandard highwaySeed.toState :=
    ⟨0,(-2,-2),by unfold DiagonalDrift;decide,highwaySeed_standard⟩
  obtain ⟨r,T,h⟩ := align std
  let t := run (rotateState r highwaySeed.toState) T
  let v := subPoint p t.pos
  refine ⟨translate v t,?_,h.heading,?_⟩
  · change addPoint (subPoint p t.pos) t.pos=p
    apply Prod.ext <;> simp only [addPoint,subPoint] <;> omega
  intro i
  rw [translate_readColor]
  exact h.reads i

private theorem live_agree {a b : Board} {X B : Int}
    (ha : SeedMatch X B a) (hb : SeedMatch X B b)
    (p : Point) (hp : SeedLive X B p) : a p=b p := by
  let i := (p.1-X).toNat
  let j := (weight p-B).toNat
  obtain ⟨x,m,l,r⟩ := hp
  have hj : j≤10 := by unfold j;omega
  have e : seedPoint X B i j=p := by
    apply Prod.ext <;> simp only [seedPoint,i,j,weight] at * <;> omega
  rw [←e,ha i j hj r,hb i j hj r]

theorem track_of_seed (d : s.dir=.east) (mask : SeedMatch s.pos.1 (weight s.pos-2) s.board) :
    Track s := by
  obtain ⟨u,hp,h⟩ := reference s.pos
  have other := h.matches
  rw [hp] at other
  have coupled (i : Nat) :
      (run s i).pos=(run u i).pos ∧ (run s i).dir=(run u i).dir ∧
      ∀ p, SeedLive s.pos.1 (weight s.pos-2) p → (run s i).board p=(run u i).board p := by
    induction i with
    | zero => exact ⟨hp.symm,d.trans h.heading.symm,live_agree mask other⟩
    | succ i ih =>
      obtain ⟨a,b,c⟩ := ih
      have hc := c _ (seed_stays d mask i)
      have color : (run s i).board (run s i).pos=(run u i).board (run u i).pos :=
        hc.trans (congrArg (run u i).board a)
      simp only [run_succ,step]
      refine ⟨by rw [color,a,b],by rw [color,b],?_⟩
      intro p l
      simp only [flip,a,c p l]
  refine ⟨d,?_⟩
  intro i
  obtain ⟨a,_,c⟩ := coupled i
  have p := c _ (seed_stays d mask i)
  exact p.trans ((congrArg (run u i).board a).trans (h.reads i))

def Hits (s : State) (n : Nat) : Prop :=
  ∃ r X Y ps, Fresh (rotateState r s) X Y ∧
    Reports (run (rotateState r s) n).board X Y ps ∧ badge X Y ps=true

theorem Hits.standard (h : Hits s n) : EventuallyStandard s := by
  obtain ⟨r,_,_,_,old,l,e⟩ := h
  obtain ⟨T,v,hv,hh⟩ := positive old l e
  have back := hh.rotate (inverseRotation r)
  rw [rotateState_inverse] at back
  refine ⟨T,_,?_,back⟩
  obtain ⟨x,y⟩ := v
  rcases hv with ⟨hx,hy⟩
  cases r <;> simp [DiagonalDrift,rotatePoint,inverseRotation] at hx hy ⊢ <;> omega

theorem Hits.reads (h : Hits s n) (i : Nat) : readColor s (n+i)=hue i := by
  obtain ⟨r,X,Y,ps,old,l,e⟩ := h
  obtain ⟨p,d,k⟩ := (badge_iff old l).mp e
  have tau := track_of_seed d (by rw [p];exact k)
  have t := tau.reads i
  rw [rotate_run,rotate_readColor] at t
  unfold readColor at t ⊢
  rw [run_add]
  exact t

theorem hue_minimal {d : Nat} (h : ∀ i, hue (d+i)=hue i) : d%104=0 := by
  by_cases e : d%104=0
  · exact e
  have small : d%104<104 := by omega
  obtain ⟨j,k⟩ := highwayWord_no_short_period ⟨d%104,small⟩ (by simp only;omega)
  have eq := h (j.val+102)
  unfold hue certifiedColor at eq
  apply False.elim
  apply k
  unfold certifiedColor
  simp only
  rw [show (d+(j.val+102)+2)%104=(j.val+d%104)%104 by omega,
    show (j.val+102+2)%104=j.val%104 by omega] at eq
  exact eq

private theorem phase_le (h : Hits s n) (k : Hits s m) (le : n≤m) : n%104=m%104 := by
  have period (i : Nat) : hue (m-n+i)=hue i := by
    rw [←h.reads,show n+(m-n+i)=m+i by omega,k.reads]
  have q := hue_minimal period
  omega

theorem Hits.phase (h : Hits s n) (k : Hits s m) : n%104=m%104 := by
  by_cases e : n≤m
  · exact phase_le h k e
  exact (phase_le k h (by omega)).symm

#print axioms align
#print axioms track_of_seed
#print axioms Hits.standard
#print axioms Hits.reads
#print axioms Hits.phase
end LangtonsAnt.Pigment.Seal
