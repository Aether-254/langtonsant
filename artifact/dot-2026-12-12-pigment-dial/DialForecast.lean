import DialSearch

/-!
# What a decoded black list determines

A successful test fixes the present pose, every future pose and
color, and the time difference to any other successful test on the
same orbit. All lists are genuine reports from that orbit.
-/
namespace LangtonsAnt.Pigment.Dial
open Seal
set_option maxHeartbeats 0
variable {f : FiniteState} {ps qs : List Point} {i j : Fin 104} {n m : Nat}
    {r r' : Direction} {v w : Point}

def forecast (a : Label) (k : Nat) : Point × Direction × Bool :=
  let d := puppet (a.1.val+k)
  let u := inverseRotation a.2.1
  (rotatePoint u (subPoint d.1 a.2.2),rotateDir u d.2,hue (a.1.val+k))

theorem forecast_eq (l : Lists (run f.toState n).board ps)
    {a : Label} (hit : decode f ps=some a) (k : Nat) :
    forecast a k=((run f.toState (n+k)).pos,(run f.toState (n+k)).dir,
      readColor f.toState (n+k)) := by
  obtain ⟨i,r,v⟩ := a
  have h := (decode_iff l).mp hit
  obtain ⟨p,d⟩ := h.positions k
  obtain ⟨q,t⟩ := placed root_track root_start (i.val+k)
  rw [q] at p;rw [t] at d
  unfold forecast
  dsimp only
  rw [←p,←d,h.colors k]
  have eq (a : Point) : subPoint (addPoint v a) v=a := by
    apply Prod.ext <;> simp only [subPoint,addPoint] <;> omega
  rw [eq,rotatePoint_inverse]
  cases r <;> cases (run f.toState (n+k)).dir <;> rfl

def delay (a b : Label) : Int :=
  52*(a.2.2.1-b.2.2.1)+b.1.val-a.1.val

theorem delay_eq (l : Lists (run f.toState n).board ps)
    (u : Lists (run f.toState m).board qs) {a b : Label}
    (x : decode f ps=some a) (y : decode f qs=some b) :
    delay a b=(m:Int)-n := by
  obtain ⟨i,r,v⟩ := a
  obtain ⟨j,r',w⟩ := b
  exact (times ((decode_iff l).mp x) ((decode_iff u).mp y)).1.symm

theorem one_time (l : Lists (run f.toState n).board ps)
    (u : Lists (run f.toState m).board ps) (h : recognize f ps=true) : m=n := by
  obtain ⟨i,r,v,a⟩ := (recognize_iff l).mp h
  have p := (decode_iff l).mpr a
  have e := delay_eq l u p p
  simp only [delay] at e
  omega

theorem regular (h : EventuallyStandard f.toState) :
    ∃ (r : Direction) (T : Nat) (v : Point), ∀ k (i : Fin 104) ps,
      Lists (run f.toState (T+104*k+i.val)).board ps →
        decode f ps=some (i,r,(v.1-2*(k:Int),v.2+2*(k:Int))) := by
  obtain ⟨r,T,v,g⟩ := every f.finiteSupport h
  exact ⟨r,T,v,fun k i _ l => (decode_iff l).mpr (g k i)⟩

#print axioms forecast_eq
#print axioms delay_eq
#print axioms one_time
#print axioms regular
end LangtonsAnt.Pigment.Dial
