import StrideClear

/-!
# Weight-sensitive exact physical return from a read collision
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

open Corner.Tip

variable {s : State} {p a k : Nat}

theorem Rail.lock (h : Rail s p a) (hk : 0<k) (hc : ∀ r<window p a,
    readColor s r=readColor s (r+tick p k)) :
    ∃ w : Point, w.1=↑(k*a) ∧ HighwayFrom s 0 (tick p k) w ∧
      ∀ r, readColor s r=readColor s (r+tick p k) := by
  obtain ⟨hv,hg⟩ := (h.posts k).pair hk (Nat.le_refl _)
  simp only [tick_zero,run_zero,Nat.sub_zero] at hv hg
  have hw : (vector s 0 (tick p k)).1=↑(k*a) := by
    simp only [vector,subPoint,Nat.zero_add,run_zero,h.at_post]
    omega
  have hp : 0<tick p k :=
    Nat.mul_pos (by have := h.price;omega) hk
  exact ⟨_,hw,hg.pump hp (by omega) hc (fun _ ha _ => h.guard ha)⟩

def code (p a : Nat) (s : State) :=
  pack (readColor s) (List.range (window p a))

theorem code_lt (p a : Nat) (s : State) : code p a s<limit p a := by
  have h := pack_lt (readColor s) (List.range (window p a))
  rw [List.length_range] at h
  exact h

theorem Rail.pump (h : Rail s p a) :
    ∃ i k : Nat, ∃ w : Point, 0<k ∧ i+k≤limit p a ∧ w.1=↑(k*a) ∧
      HighwayFrom (run s (tick p i)) 0 (tick p k) w ∧
      ∀ r, readColor (run s (tick p i)) r=readColor (run s (tick p i)) (r+tick p k) := by
  obtain ⟨i,j,hi,hj,he⟩ := repeat_index
    (fun i _ => code_lt p a (run s (tick p i)))
  have ht : tick p i+tick p (j-i)=tick p j := pair_tick p (Nat.le_of_lt hi)
  have hc (r : Nat) (hr : r<window p a) :
      readColor (run s (tick p i)) r=readColor (run s (tick p i)) (r+tick p (j-i)) := by
    have hh := pack_unique he r (List.mem_range.mpr hr)
    unfold readColor at hh ⊢
    rw [Nat.add_comm r (tick p (j-i)),run_add (run s (tick p i)),←run_add s (tick p i) (tick p (j-i)),ht]
    exact hh
  obtain ⟨w,hw,hh,hr⟩ := (h.after i).lock (k:=j-i) (by omega) hc
  exact ⟨i,j-i,w,by omega,by omega,hw,hh,hr⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Rail.lock
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.code_lt
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Rail.pump
