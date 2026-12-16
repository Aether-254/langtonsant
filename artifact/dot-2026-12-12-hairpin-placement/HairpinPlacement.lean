import HairpinWeave

/-!
# Signed placement of disjoint hairpin strips

Relocate an entire witness by a direct isometry. To swap the strip
order without also swapping the prescribed physical clock minima,
only reverse the unpadded symmetric-clock core.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Placement
open TimeReversal Onset Plane Weave

variable {s : State} {T t A B : Nat} {q d : Direction} {L R X Y : Int}

def send (d q : Direction) := rotateDir q (inverseRotation d)
def offset (q : Direction) (a : Int) := rotatePoint q (0,a)
def place (d q : Direction) (a : Int) (s : State) :=
  pose (send d q) (offset q a) s

theorem sends (d q : Direction) :
    rotatePoint (send d q) (drift d)=drift q := by
  cases d <;> cases q <;> rfl

theorem level (d q : Direction) (a : Int) (p : Point) :
    Plane.measure q (addPoint (offset q a) (rotatePoint (send d q) p))=a+Plane.measure d p := by
  cases d <;> cases q <;>
    simp only [Plane.measure,send,offset,inverseRotation,rotatePoint,rotateDir,
      Direction.left,Direction.right,addPoint] <;> omega

theorem physical (h : Physical s T) (o : Direction) (p : Point) :
    Physical (pose o p s) T := by
  obtain ⟨P,v,hp,hw⟩ := h.1
  refine ⟨⟨P,_,hp,(hw.rotate o).translate p⟩,?_⟩
  intro k n hn w hg
  have back : HighwayFrom (normalize o p (pose o p s)) k n (rotatePoint (inverseRotation o) w) :=
    (hg.translate (negPoint p)).rotate (inverseRotation o)
  rw [normalize_pose] at back
  exact h.2 k n hn _ back

theorem framed (h : Frame s d X) (q : Direction) (a : Int) :
    Frame (place d q a s) q (a+X) := by
  have pos (k : Nat) :
      Plane.measure q (run (place d q a s) k).pos=a+Plane.measure d (run s k).pos := by
    rw [place,pose_run]
    exact level _ _ _ _
  constructor
  · obtain ⟨i,hi⟩ := cycle_of_tail h.tail
    exact (hi.short.pose_cycle (send d q) (offset q a)).tail (by omega)
  · have ht := (h.law.rotate (send d q)).translate (offset q a)
    rw [sends] at ht
    exact ht
  · constructor
    · intro k
      rw [pos]
      have := h.strip.bounded k
      omega
    · intro b N
      obtain ⟨k,hk,he⟩ := h.strip.returns b N
      exact ⟨k,hk,by rw [pos,he];omega⟩

theorem placed (h : Witness s T d X Y A B) (q : Direction) (a : Int) :
    Witness (place d q a s) T q (a+X) (a+Y) A B := by
  refine ⟨finiteSupport_translate (finiteSupport_rotate h.finite _) _,
    ⟨?_,?_⟩,physical h.forward _ _,?_⟩
  · rw [place,reverse_pose]
    exact framed h.joined.left q a
  · rw [place,pose_run]
    exact framed h.joined.right q a
  · rw [returning,place,pose_run,reverse_pose]
    exact physical h.backward _ _

theorem shifted (h : Witness s T d X Y A B) (q : Direction)
    (he : R-L=Y-X) : ∃ r, Witness r T q L R A B := by
  have g := placed h q (L-X)
  rw [show L-X+X=L by omega,show L-X+Y=R by omega] at g
  exact ⟨_,g⟩

/-- Reversing the core uses the time-reversal involution, not a spatial
reflection. At every cut j+k the transformed state, heading and colour are
the transported reversed ones. In particular the read bit is complemented. -/
theorem backtracks (s : State) (o : Direction) (p : Point) (j k : Nat) :
    run (pose o p (returning s (j+k))) k=reverseC (pose o p (run s j)) ∧
    (run (pose o p (returning s (j+k))) k).dir=
      oppositeC (rotateDir o (run s (j+1)).dir) ∧
    readColor (pose o p (returning s (j+k))) k=(!readColor s j) := by
  rw [pose_run,returning,run_reverseC_run,reverse_pose]
  refine ⟨rfl,(opp_turn o (run s (j+1)).dir).symm,?_⟩
  rw [pose,translate_readColor,rotate_readColor,read_reverseC_run]

theorem oriented (h : CoreCase t (R-L).natAbs) (q : Direction) :
    ∃ s, Witness s t q L R t t := by
  obtain ⟨s,d,X,Y,h,e⟩ := h
  rcases (show R-L=Y-X ∨ R-L=X-Y by omega) with a|a
  · exact shifted h q a
  · exact shifted h.mirror q a

/-- Prescribe the direction and both absolute bands as well as the
length and both physical clocks. Initial boards are finite. -/
theorem finite (hd : 11≤(R-L).natAbs) :
    (∃ s, Witness s T q L R A B) ↔ Conditions T A B (R-L).natAbs := by
  constructor
  · rintro ⟨s,h⟩
    exact necessary h.joined h.forward h.backward
  · rintro ⟨ha,hb,ht,ho,hu⟩
    obtain ⟨s,h⟩ := oriented (core_case hd ho hu) q
    obtain ⟨r,g⟩ := h.pad (T-B) (T-A)
    rw [show A+B-T+(T-B)+(T-A)=T by omega,show A+B-T+(T-B)=A by omega,
      show A+B-T+(T-A)=B by omega] at g
    exact ⟨r,g⟩

theorem arbitrary (hd : 11≤(R-L).natAbs) :
    (∃ s, Joined s T q L R ∧ Physical s A ∧ Physical (returning s T) B) ↔
      Conditions T A B (R-L).natAbs := by
  constructor
  · rintro ⟨s,h,hf,hb⟩
    exact necessary h hf hb
  · intro hc
    obtain ⟨s,h⟩ := (finite (q:=q) hd).mpr hc
    exact ⟨s,h.joined,h.forward,h.backward⟩

/-- Any disjoint-strip encounter admits a finite-board replacement
keeping the exact absolute strips, common direction and clocks. -/
theorem replace_finite (hd : 11≤(R-L).natAbs) (h : Joined s T q L R)
    (hf : Physical s A) (hb : Physical (returning s T) B) :
    ∃ r, Witness r T q L R A B :=
  (finite hd).mpr (necessary h hf hb)

end LangtonsAnt.Bilateral.Hairpin.Placement
