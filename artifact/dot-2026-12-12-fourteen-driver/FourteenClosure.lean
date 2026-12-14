import FourteenCapture
import FourteenReplay
import SpanThirteenConsequences
import DiagonalStripExactClassification

/-! From one fresh aligned crossing to both orientations of eventual
diagonal-strip capture. The finite local certificate is a premise. -/
namespace LangtonsAnt.Fourteen

open DiagonalStrip Subband.ProjectedControl

set_option maxHeartbeats 0

/-- The finite-aperture conclusion needed from a local classification.
Q is counted in pairs of lambda levels. -/
def LocalCapture (Q : Nat) : Prop :=
  ∀ {s : State} {X B : Int} {N : Nat},
    s.pos.1<X-3 →
    (∀ p : Point, X-3≤p.1 → s.board p=false) →
    (B+1)%2=axisParity s →
    (∀ i≤N, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14) →
    2*(X+(Q:Int))-B≤lambda (run s N).pos →
    EventuallyStandard s

theorem LocalCapture.east {Q : Nat} (hc : LocalCapture Q) {s : State} {B : Int} {T : Nat}
    (hf : FiniteSupport s.board) (ha : (B+1)%2=axisParity s) (he : EscapesEast s)
    (hband : ∀ n≥T, B≤weight (run s n).pos ∧ weight (run s n).pos≤B+14) :
    EventuallyStandard s := by
  let u := run s T
  obtain ⟨A,hA,hfresh⟩ := fresh_east_cut (finiteSupport_run s hf T)
  let X := A+3
  obtain ⟨N,hN⟩ := he (X+(Q:Int)+7)
  have hpos : X+(Q:Int)+7 < (run u N).pos.1 := by
    change X+(Q:Int)+7 < (run (run s T) N).pos.1
    rw [←run_add]
    exact hN _ (by omega)
  have hb (i : Nat) : B≤weight (run u i).pos ∧ weight (run u i).pos≤B+14 := by
    change B≤weight (run (run s T) i).pos ∧ weight (run (run s T) i).pos≤B+14
    rw [←run_add]
    exact hband _ (by omega)
  have hu : u.pos.1<X-3 := by dsimp [u,X]; omega
  have hw : ∀ p : Point, X-3≤p.1 → u.board p=false := by
    intro p hp
    exact hfresh p (by dsimp [X] at hp;omega)
  have hax : (B+1)%2=axisParity u := ha.trans (axisParity_run s T).symm
  have hfar : 2*(X+(Q:Int))-B≤lambda (run u N).pos := by
    have h := (hb N).2
    unfold weight lambda at *
    omega
  exact EventuallyStandard.of_run (n:=T) (hc hu hw hax (fun i _ => hb i) hfar)

theorem LocalCapture.aligned {Q : Nat} (hc : LocalCapture Q)
    {s : State} {B : Int} {T : Nat} (hf : FiniteSupport s.board)
    (ha : (B+1)%2=axisParity s)
    (hband : ∀ n≥T, B≤weight (run s n).pos ∧ weight (run s n).pos≤B+14) :
    EventuallyStandard s := by
  rcases strip_tail_escapes_one_end s B 14 T hband with he|hw
  · exact hc.east hf ha he hband
  · let u := rotateState .south s
    have he : EscapesEast u := by
      intro x
      obtain ⟨N,hN⟩ := hw (-x)
      refine ⟨N,fun n hn => ?_⟩
      rw [show u=rotateState .south s by rfl,rotate_run]
      change x < -(run s n).pos.1
      have h := hN n hn
      omega
    have hb (n : Nat) (hn : T≤n) :
        -B-14≤weight (run u n).pos ∧ weight (run u n).pos≤-B-14+14 := by
      rw [show u=rotateState .south s by rfl,rotate_run]
      have h := hband n hn
      simp only [weight,rotateState,rotatePoint] at h ⊢
      omega
    have hax : (-B-14+1)%2=axisParity u := by
      unfold u axisParity
      unfold axisParity at ha
      cases hd : s.dir <;>
        simp [hd,rotateState,rotatePoint,rotateDir,Direction.right,Direction.horizontal,weight] at ha ⊢ <;>
        omega
    obtain ⟨n,v,hv,hs⟩ := hc.east (finiteSupport_rotate hf .south) hax he hb
    have h := hs.rotate .south
    change StandardHighwayFrom (rotateState .south (rotateState .south s)) n _ at h
    rw [rotate_south_twice] at h
    refine ⟨n,_,?_,h⟩
    obtain ⟨x,y⟩ := v
    rcases hv with ⟨hx,hy⟩
    simp [DiagonalDrift,rotatePoint] at hx hy ⊢
    omega

/-- The odd strip loses one vertical rim, giving a correctly aligned
span-fourteen search; the direction of escape can be either sign. -/
theorem LocalCapture.span_fifteen {Q : Nat} (hc : LocalCapture Q) : SpanSound 15 := by
  intro s hf B T hs
  obtain ⟨D,M,_,_,ha,hb⟩ := WidthTen.trim_odd_strip hf B 14 (by decide) T
    (fun j hj => by have h := hs j hj; omega)
  exact hc.aligned hf ha hb

theorem LocalCapture.oriented_fifteen {Q : Nat} (hc : LocalCapture Q)
    {s : State} (hf : FiniteSupport s.board) (hs : OrientedSpan 15 s) : EventuallyStandard s :=
  SpanSound.oriented (LocalCapture.span_fifteen hc) hf hs

theorem LocalCapture.captured_fifteen {Q : Nat} (hc : LocalCapture Q)
    {s : State} (hf : FiniteSupport s.board) (hs : CapturedAtWidth 15 s) : EventuallyStandard s := by
  apply hc.oriented_fifteen hf
  obtain ⟨a,B,T,hs⟩ := hs
  cases a
  · refine ⟨.west,B,T,fun n hn => ?_⟩
    rw [rotate_run]
    have h := hs n hn
    simp only [transverse,Bool.false_eq_true,ite_false] at h
    change B≤ -(run s n).pos.2+(run s n).pos.1 ∧
      -(run s n).pos.2+(run s n).pos.1≤B+15
    omega
  · refine ⟨.north,B,T,fun n hn => ?_⟩
    rw [rotate_run]
    exact hs n hn

theorem Control.localCapture {Q : Nat} (data : Control Q) : LocalCapture Q := by
  intro s X B N hw hf ha hb he
  exact capture_budget data hw hf ha hb he

theorem Control.span_fifteen {Q : Nat} (data : Control Q) : SpanSound 15 :=
  LocalCapture.span_fifteen (Control.localCapture data)

theorem Control.captured_fifteen {Q : Nat} (data : Control Q)
    {s : State} (hf : FiniteSupport s.board) (hs : CapturedAtWidth 15 s) : EventuallyStandard s :=
  LocalCapture.captured_fifteen (Control.localCapture data) hf hs

#print axioms Control.span_fifteen
#print axioms Control.captured_fifteen
#print axioms LocalCapture.east
#print axioms LocalCapture.aligned
#print axioms LocalCapture.span_fifteen
#print axioms LocalCapture.captured_fifteen
end LangtonsAnt.Fourteen
