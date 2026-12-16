import ReturnFresh

/-!
# A finite physical-return test with a full start-of-time guarantee
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

def Matches (s : State) (p a k : Nat) :=
  ∀ i<window p a, readColor s i=readColor s (i+tick p k)

structure Pass (s : State) (p a k : Nat) : Prop where
  positive : 0<tick p k
  first : Fresh s
  last : Fresh (run s (tick p k))
  facing : (run s (tick p k)).dir=s.dir
  price : (vector s 0 (tick p k)).1=↑(k*a)
  same : Matches s p a k
  cover : ∀ j<tick p k, s.pos.1≤(run s (window p a+j)).pos.1

variable {s : State} {p a k : Nat}

theorem rail_pass (h : Rail s p a) (hk : 0<k) (hm : Matches s p a k) :
    Pass s p a k := by
  have hp : 0<p := by have := h.price;omega
  refine ⟨Nat.mul_pos (by omega) hk,(h.posts 0).fresh 0 (Nat.le_refl _),
    (h.posts k).fresh k (Nat.le_refl _),?_,?_,hm,fun j _ => h.guard (Nat.le_add_right _ j)⟩
  · exact ((h.posts k).face k (Nat.le_refl _)).trans
      ((h.posts 0).face 0 (Nat.le_refl _)).symm
  simp only [vector,subPoint,Nat.zero_add,run_zero,h.at_post]
  omega

theorem Pass.guide (h : Pass s p a k) :
    Guide s.pos.1 (vector s 0 (tick p k)) s (run s (tick p k)) := by
  let P := tick p k
  let w := vector s 0 P
  have hp : (run s P).pos=addPoint w s.pos := by
    unfold w vector
    simp only [subPoint,addPoint,Nat.zero_add,run_zero]
    exact Prod.ext (by omega) (by omega)
  refine ⟨hp.symm,h.facing.symm,?_⟩
  intro z hz
  change s.pos.1+w.1≤z.1 at hz
  change s.board (subPoint z w)=(run s P).board z
  have he : Fresh (run s P) := h.last
  rw [h.first _ (by simp only [subPoint];omega),
    he _ (by rw [hp];simp only [addPoint];omega)]

theorem Pass.sound (h : Pass s p a k) :
    HighwayFrom s 0 (tick p k) (vector s 0 (tick p k)) ∧
      ∀ n, readColor s n=readColor s (n+tick p k) := by
  apply h.guide.pump h.positive (by rw [h.price];omega) h.same
  intro i hi hu
  have hh := h.cover (i-window p a) (by omega)
  rwa [Nat.add_sub_of_le hi] at hh

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.rail_pass
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Pass.guide
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Pass.sound
