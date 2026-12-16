import TackLap

/-!
# A genuine infinite progression, not a spacing heuristic

All listed records are original first hits, in one chart r, with
successive heights differing by two. No sampling of nonconsecutive
levels is allowed. Y is nondecreasing throughout the displayed tail.
-/
namespace LangtonsAnt.Pigment.Tack
open Inlet Palette
set_option maxHeartbeats 830000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point}
  {t u i j K : Nat} {time : Nat → Nat} {pos : Nat → Point}

structure Series (s : State) (r : Direction) (time : Nat → Nat) (pos : Nat → Point) : Prop where
  site : ∀ i, Record s (time i) r (pos i)
  rise : ∀ i, Bight.level r (pos (i+1))=Bight.level r (pos i)+2
  north : ∀ i, Y r (pos i)≤Y r (pos (i+1))

theorem unique (z : Record s t r o) (v : Record s u r p)
    (h : Bight.level r o=Bight.level r p) : t=u ∧ o=p := by
  have x : ¬t<u := by
    intro l
    have w := v.past t l
    rw [z.endAt] at w;omega
  have y : ¬u<t := by
    intro l
    have w := z.past u l
    rw [v.endAt] at w;omega
  have e : t=u := by omega
  exact ⟨e,by rw [←z.endAt,←v.endAt,e]⟩

theorem Series.level (a : Series s r time pos) (i : Nat) :
    Bight.level r (pos i)=Bight.level r (pos 0)+2*(i:Int) := by
  induction i with
  | zero => simp
  | succ i ih => rw [a.rise,ih];omega

theorem Series.later (a : Series s r time pos) (K : Nat) :
    ∃ i, (K:Int)<Bight.level r (pos i) := by
  refine ⟨((K:Int)-Bight.level r (pos 0)+1).toNat,?_⟩
  rw [a.level];omega

theorem Series.block (a : Series s r time pos) (l : i≤j) :
    Train s r (time i) (pos i) (time j) (pos j) 0 := by
  obtain ⟨k,rfl⟩ := Nat.le.dest l
  clear l
  induction k with
  | zero => exact .start (a.site _)
  | succ k ih => exact ih.rise (a.site _) (a.rise _) (a.north _)

theorem Series.cap (a : Series s r time pos) (b : Upper s K)
    (w : (K:Int)<Bight.level r (pos i)) (l : i≤j) :
    X r (pos j)≤X r (pos i)+1 := (b.zero w (a.block l)).2

theorem Series.stable (a : Series f.toState r time pos)
    (x : ∀ i, X r (pos i)≤X r (pos (i+1))) (b : ¬Quay.Direct f 2) :
    ∃ m, ∀ j≥m, X r (pos j)=X r (pos m) := by
  obtain ⟨k,w⟩ := failure b
  obtain ⟨i,u⟩ := a.later k
  have mono (m n : Nat) (l : m≤n) : X r (pos m)≤X r (pos n) := by
    obtain ⟨d,rfl⟩ := Nat.le.dest l
    clear l
    induction d with
    | zero => exact Int.le_refl _
    | succ d ih => exact Int.le_trans ih (x _)
  by_cases z : ∃ m≥i, X r (pos i)<X r (pos m)
  · obtain ⟨m,v,y⟩ := z
    refine ⟨m,?_⟩
    intro j l
    have p := a.cap w u (show i≤j by omega)
    have q := mono _ _ l
    omega
  refine ⟨i,?_⟩
  intro j l
  have p := mono i j l
  have q : ¬X r (pos i)<X r (pos j) := fun h => z ⟨j,l,h⟩
  omega

#print axioms unique
#print axioms Series.level
#print axioms Series.later
#print axioms Series.block
#print axioms Series.cap
#print axioms Series.stable
end LangtonsAnt.Pigment.Tack
