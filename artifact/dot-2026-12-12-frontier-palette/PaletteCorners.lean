import PaletteEdge

/-!
# A pair of singleton contour marks from a separated visit pair

The loss in horizontal locality is shared by the two marks: the
combined excess beyond the two original visit windows can be at most
the excess of the final vertical separation above fourteen.
-/
namespace LangtonsAnt.Palette
set_option maxHeartbeats 0

variable {s : State} {B X d : Int} {n N : Nat}

def Separated (s : State) (n : Nat) (X : Int) : Prop :=
  ∃ i≤n, ∃ j≤n, X-6≤(run s i).pos.1 ∧ (run s i).pos.1≤X+11 ∧
    X≤(run s j).pos.1 ∧ (run s j).pos.1≤X+17 ∧
    weight (run s i).pos+14≤weight (run s j).pos

structure Priced (P : Point → Prop) (X B d : Int) (l r : Point) : Prop where
  low : P l
  high : P r
  lx : X-6-d≤l.1 ∧ l.1≤X+11
  rx : X≤r.1 ∧ r.1≤X+17+d
  lw : B≤weight l ∧ weight l≤B+d
  rw : B+14≤weight r ∧ weight r≤B+14+d
  gap : weight l+14≤weight r
  budget : max (X-6-l.1) 0 + max (r.1-(X+17)) 0 ≤ weight r-weight l-14

abbrev Pair (s : State) (N : Nat) := Priced (Single s N)
def Owed (s : State) (N : Nat) (p : Point) : Prop :=
  p=(run s N).pos ∨ Single s N p

theorem billed (cut : Separated s n X) (hn : n≤N)
    (band : ∀ i≤N, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14+d)
    (start : s.pos.1<X-6-d)
    (fresh : ∀ p : Point, X-6-d≤p.1 → p.1≤X+17+d → s.board p=false) :
    ∃ l r, Priced (Owed s N) X B d l r := by
  obtain ⟨i,hi,j,hj,a,b,c,e,gap⟩ := cut
  obtain ⟨k,hk,u,v,pk⟩ := find_peak (rotateState .south s) N i (by omega)
  obtain ⟨t,ht,x,y,pt⟩ := find_peak s N j (by omega)
  rw [rotate_run,rotate_run] at u v
  simp only [rotateState,rotatePoint] at u v
  have lo := (band k hk).1
  have high := (band t ht).2
  have h :
      X-6-d≤(run s k).pos.1 ∧ (run s k).pos.1≤X+11 ∧
      X≤(run s t).pos.1 ∧ (run s t).pos.1≤X+17+d ∧
      weight (run s k).pos+14≤weight (run s t).pos ∧
      max (X-6-(run s k).pos.1) 0 + max ((run s t).pos.1-(X+17)) 0 ≤
        weight (run s t).pos-weight (run s k).pos-14 := by
    unfold weight at gap lo high ⊢
    omega
  obtain ⟨kl,kr,tl,tr,diff,cost⟩ := h
  have hd : 0≤d := by omega
  refine ⟨(run s k).pos,(run s t).pos,?_,?_,⟨kl,kr⟩,⟨tl,tr⟩,⟨lo,by omega⟩,
    ⟨by omega,high⟩,diff,cost⟩
  · by_cases done : (run s k).pos=(run s N).pos
    · exact Or.inl done
    right
    have w : (rotateState .south s).pos ≠ (run (rotateState .south s) k).pos := by
      intro eq
      rw [rotate_run] at eq
      have z := congrArg Prod.fst eq
      simp only [rotateState,rotatePoint] at z
      omega
    have z : (run (rotateState .south s) N).pos ≠ (run (rotateState .south s) k).pos := by
      intro eq
      rw [rotate_run,rotate_run] at eq
      apply done
      have ex := congrArg Prod.fst eq
      have ey := congrArg Prod.snd eq
      simp only [rotateState,rotatePoint] at ex ey
      exact Prod.ext (by omega) (by omega)
    have f : (rotateState .south s).board (run (rotateState .south s) k).pos=false := by
      rw [rotate_run]
      change s.board (rotatePoint (inverseRotation .south)
        (rotatePoint .south (run s k).pos))=false
      rw [rotatePoint_inverse]
      exact fresh _ kl (by omega)
    have g := (peak_single hk rfl pk w z f).back
    rw [rotate_run] at g
    simpa only [rotateState,rotatePoint,Int.neg_neg] using g
  · by_cases done : (run s t).pos=(run s N).pos
    · exact Or.inl done
    right
    refine peak_single ht rfl pt ?_ (Ne.symm done) (fresh _ (by omega) tr)
    · intro eq
      have z := congrArg Prod.fst eq
      omega

theorem corners (cut : Separated s n X) (hn : n≤N)
    (band : ∀ i≤N, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14+d)
    (start : s.pos.1<X-6-d)
    (fresh : ∀ p : Point, X-6-d≤p.1 → p.1≤X+17+d → s.board p=false)
    (stop : (run s N).pos.1<X-6-d ∨ X+17+d<(run s N).pos.1) :
    ∃ l r, Pair s N X B d l r := by
  obtain ⟨l,r,hl,hr,a,b,c,e,g,h⟩ := billed cut hn band start fresh
  refine ⟨l,r,?_,?_,a,b,c,e,g,h⟩
  · rcases hl with eq|paid
    · rw [eq] at a;omega
    exact paid
  · rcases hr with eq|paid
    · rw [eq] at b;omega
    exact paid

#print axioms billed
#print axioms corners
end LangtonsAnt.Palette
