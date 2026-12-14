import EdgeRead
import TurnRead

/-!
# Sharpness on edges, including scaled clocks

Reindexing an incoming-pose price by the actual step changes a
window sum by two endpoint terms. The square test is exact in
both formulations, even allowing a common denominator.
-/
namespace LangtonsAnt.ReadClock

def onArrival (J : Toll) : TurnToll := fun q d b => J (move q (turn b d)) (turn b d)

theorem arrival_traffic (J : Toll) (s : State) (n : Nat) :
    turnTotal (onArrival J) s n = traffic J s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [turnTotal,traffic,ih]
    rfl

theorem arrival_contrast (a : Int) (J : Toll) (q : Point) :
    contrast a (onArrival J) q = 0 := by
  unfold contrast
  rcases axes a q with ⟨_,hf,hs⟩|⟨_,hf,hs⟩ <;> rw [hf,hs] <;>
    simp [onArrival,turn,Direction.left,Direction.right] <;> omega

theorem arrival_signature (a : Int) (J : Toll) (x y : Int) :
    signature a (onArrival J) x y = 4 * lap a J x y := by
  unfold signature lap
  split <;> simp [contrastSum,arrival_contrast,onArrival,turn,
    Direction.left,Direction.right,move] <;> omega

theorem arrival_iff (m a : Int) (J : Toll) :
    Scalable m a (onArrival J) ↔ LapRule m a J := by
  simp only [scaled_classification,SpinRule,arrival_signature,LapRule]

theorem arrival_integral (m a : Int) (J : Toll) :
    (∃ W P, TurnLaw m a (onArrival J) W P) ↔ Scalable m a (onArrival J) := by
  rw [turn_classification,scaled_classification]
  have ht : Solvable m a (onArrival J) := fun q => ⟨0,by rw [arrival_contrast];simp⟩
  exact ⟨And.right,fun h => ⟨ht,h⟩⟩

theorem directed_lap {a : Int} {p : Point} {e : Direction}
    (h : Allowed a p e) : ∃ x y, lap a (directed p e) x y = 1 := by
  obtain ⟨u,v⟩ := p
  cases e with
  | north =>
    refine ⟨u-1,v-1,?_⟩
    simp [lap,directed,Allowed,Across,weight,Direction.horizontal] at h ⊢
    (repeat' first | split | omega)
  | east =>
    refine ⟨u-1,v-1,?_⟩
    simp [lap,directed,Allowed,Across,weight,Direction.horizontal] at h ⊢
    (repeat' first | split | omega)
  | south =>
    refine ⟨u,v,?_⟩
    simp [lap,directed,Allowed,Across,weight,Direction.horizontal] at h ⊢
    (repeat' first | split | omega)
  | west =>
    refine ⟨u,v,?_⟩
    simp [lap,directed,Allowed,Across,weight,Direction.horizontal] at h ⊢
    (repeat' first | split | omega)

theorem sharp_directed {a : Int} {p : Point} {e : Direction}
    (h : Allowed a p e) (m : Int) :
    Scalable m a (onArrival (directed p e)) ↔ m ∣ 4 := by
  rw [arrival_iff]
  constructor
  · intro ht
    obtain ⟨x,y,he⟩ := directed_lap h
    simpa [he] using ht x y
  · exact fun hd x y => Int.dvd_trans hd (every_pose_four _ _ x y)

theorem sharp_actual_cut (a m : Int) (b : Bool) (i : Int) :
    Scalable m a (onArrival (prices b (BoardTrace.delta i))) ↔ m ∣ 8 := by
  rw [arrival_iff]
  constructor
  · intro ht
    obtain ⟨W,P,hp⟩ := (pose_iff _ _ _).mpr ht
    exact (sharp_cut a b i).2 m W P hp
  · exact fun hd x y => Int.dvd_trans hd (price_rule _ _ _ x y)

end LangtonsAnt.ReadClock
