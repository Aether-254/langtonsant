import SnowWindCut

/-!
# Discrete winding identity for a simple polygonal arc

The interior turns sum to the difference of edge labels plus four
times two signed crossing numbers: the moving chord from the initial
vertex, followed by the moving chord to the final vertex. This
uses only the queried positions, not the terminal position after
the final update.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path

variable (s : Path) {N i j m n : Nat}

def chord (i j : Nat) := gap (s.p i) (s.p j)

def A (i j : Nat) := cross (s.chord i j) (s.d j)

def B (i j : Nat) := cross (s.chord i j) (neg (s.d i))

theorem right (i j : Nat) :
    s.chord i (j+1)=move (s.chord i j) (s.d j) := by
  simp only [chord,s.walk,gap_right]

theorem left (i j : Nat) :
    s.chord (i+1) j=move (s.chord i j) (neg (s.d i)) := by
  simp only [chord,s.walk,gap_left]

theorem adj (i : Nat) : s.chord i (i+1)=unit (s.d i) := by
  rw [s.right]
  have hh : s.chord i i=(0,0) := (gap_zero _ _).mpr rfl
  rw [hh];rfl

theorem nz (h : s.Simple N) (hi : i<j) (hj : j<N) : s.chord i j≠(0,0) :=
  fun he => h i j hi hj ((gap_zero _ _).mp he)

theorem square (h : s.Simple N) (hi : i+1<j) (hj : j+1<N) :
    s.B i j+s.A (i+1) j=s.A i j+s.B i (j+1) := by
  unfold B A
  rw [s.left,s.right]
  refine curl _ _ _ (s.nz h (by omega) (by omega)) ?_ ?_ ?_
  · rw [←s.left];exact s.nz h hi (by omega)
  · rw [←s.right];exact s.nz h (by omega) hj
  · rw [←s.left,←s.right];exact s.nz h (by omega) hj

theorem strip (h : s.Simple N) (hm : m<j) (hj : j+1<N) :
    total m (fun i => s.B i (j+1)) + s.A 0 j =
    total m (fun i => s.B i j) + s.A m j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hs := s.square h hm hj
    have hn := ih (by omega)
    simp only [total]
    omega

theorem angle (i : Nat) :
    weight (s.b (i+1))=label (s.d (i+1))-label (s.d i)+
      4*(s.A i (i+1)+s.B i (i+2)) := by
  unfold A B
  rw [s.right i (i+1),s.adj,s.bend]
  exact corner _ _

theorem lift (h : s.Simple (n+2)) :
    total n (fun i => weight (s.b (i+1))) =
    label (s.d n)-label (s.d 0)+
      4*(total n (fun j => s.A 0 (j+1))+total n (fun i => s.B i (n+1))) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hc := ih (fun i j a b => h i j a (by omega))
    have ha := s.strip (m:=n) (j:=n+1) h (by omega) (by omega)
    have he := s.angle n
    rw [show n+2=n+1+1 by rfl] at he
    simp only [total]
    omega

#print axioms square
#print axioms strip
#print axioms angle
#print axioms lift
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path
