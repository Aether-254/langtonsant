import StrideClock

/-!
# Bounded transcript seeds for any regular eastern rail
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

open Span

def seed (p a r : Nat) : FiniteState :=
  ⟨write (0,0) .east (Code.bits (window p a) r),(0,0),.east⟩

theorem seed_size (p a r : Nat) : (seed p a r).black.length≤window p a := by
  have h := write_length (0,0) .east (Code.bits (window p a) r)
  rwa [Code.bits_length] at h

variable {s : State} {p a : Nat}

theorem Rail.copy (h : Rail s p a) :
    ∃ r<limit p a, Copy s (seed p a r).toState := by
  have hc (n : Nat) (hn : window p a≤n) : s.board (run s n).pos=false :=
    (h.posts 0).fresh 0 (Nat.le_refl _) _ (h.guard hn)
  obtain ⟨r,hr,he⟩ := tape_index (window p a) (translate (origin s) s)
  have hd : (translate (origin s) s).dir=.east := (h.posts 0).face 0 (Nat.le_refl _)
  have hf : seed p a r=trim (translate (origin s) s) (window p a) := by
    unfold seed trim
    rw [he,hd,centered]
  exact ⟨r,hr,hf.symm ▸ trim_copy hc⟩

theorem Rail.source {v : View} {t : Nat} (h : Rail (run v.s t) p a) :
    ∃ i k : Nat, ∃ w : Point, 0<k ∧ i+k≤limit p a ∧ w.1=↑(k*a) ∧
      let U := t+tick p i
      let P := tick p k
      Rail (run v.s U) p a ∧ HighwayFrom v.s U P w ∧
        ∀ n, readColor v.s (U+n)=readColor v.s (U+n+P) := by
  obtain ⟨i,k,w,hk,hi,hw,hh,hr⟩ := h.pump
  rw [←run_add] at hh
  have ht := highwayFrom_run hh
  refine ⟨i,k,w,hk,hi,hw,?_,ht,?_⟩
  · rw [run_add];exact h.after i
  intro n
  have he := hr n
  unfold readColor at he ⊢
  simp only [←run_add,←Nat.add_assoc] at he
  exact he

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.seed_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Rail.copy
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Rail.source
