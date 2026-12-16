import TipObserver

/-!
# Unphased single-mark cycles and the exact observer specification
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

variable {v : View} {t m n q : Nat}

def Phased (v : View) (t q : Nat) :=
  ∃ d<q, (∀ j<d, ¬v.front (t+j)) ∧ Train v (t+d) q

theorem Train.first (h : Train v t q) : v.front t :=
  (h 0).mpr (Nat.zero_mod q)

theorem seek_iff (hm : 0<m) (hl : v.Legit) :
    seek (marks v) m n t=true ↔
      ∃ d<n, (∀ j<d, ¬v.front (t+j)) ∧ Train v (t+d) (delay m) := by
  induction n generalizing t with
  | zero => simp [seek]
  | succ n ih =>
    rw [seek]
    cases h : marks v t
    · rw [Bool.cond_false,ih]
      have hn : ¬v.front t := Bool.eq_false_iff.mp h
      constructor
      · rintro ⟨d,hd,ha,hb⟩
        refine ⟨d+1,by omega,?_,?_⟩
        · intro j hj
          cases j with
          | zero => exact hn
          | succ j =>
            rw [show t+(j+1)=t+1+j by omega]
            exact ha j (by omega)
        rw [show t+(d+1)=t+1+d by omega]
        exact hb
      rintro ⟨d,hd,ha,hb⟩
      cases d with
      | zero => exact (hn hb.first).elim
      | succ d =>
        refine ⟨d,by omega,?_,?_⟩
        · intro j hj
          rw [show t+1+j=t+(j+1) by omega]
          exact ha (j+1) (by omega)
        rw [show t+1+d=t+(d+1) by omega]
        exact hb
    rw [Bool.cond_true,anchor_iff hm hl]
    constructor
    · exact fun h => ⟨0,by omega,by simp,h⟩
    rintro ⟨d,_,ha,hb⟩
    by_cases he : d=0
    · subst d;exact hb
    exact (ha 0 (by omega) h).elim

theorem findPhase_iff (hm : 0<m) (hl : v.Legit) :
    findPhase (marks v) t m=true ↔ Phased v t (delay m) := seek_iff hm hl

theorem Phased.cycle (h : Phased v t q) :
    Span.SignalCycle v.s v.a v.b v.c v.d t q := by
  obtain ⟨d,hd,ha,hb⟩ := h
  intro j hj
  rw [Bool.eq_iff_iff]
  change v.front (j+q) ↔ v.front j
  by_cases he : t+d≤j
  · have hx := hb (j-(t+d))
    have hy := hb (j-(t+d)+q)
    rw [Nat.add_mod_right,←Nat.add_assoc,Nat.add_sub_of_le he] at hy
    rw [Nat.add_sub_of_le he] at hx
    exact hy.trans hx.symm
  have hx := ha (j-t) (by omega)
  rw [Nat.add_sub_of_le hj] at hx
  have hy := hb (j+q-(t+d))
  rw [Nat.add_sub_of_le (by omega),Nat.mod_eq_of_lt (by omega)] at hy
  rw [hy]
  have hz : j+q-(t+d)≠0 := by omega
  exact ⟨fun h => (hz h).elim,fun h => (hx h).elim⟩

theorem phased_of_cycle (hl : v.Legit) (ho : q%2≠0) (hs : q<63)
    (h : Span.SignalCycle v.s v.a v.b v.c v.d t q) : Phased v t q := by
  obtain ⟨d,hd⟩ := List.exists_mem_of_length_pos (h.positive (by omega) (Nat.le_refl t))
  obtain ⟨hm,he⟩ := List.mem_filter.mp hd
  have hd := List.mem_range.mp hm
  refine ⟨d,hd,?_,h.train hl ho hs (Nat.le_add_right t d) he⟩
  intro j hj hx
  have hp := (h.train hl ho hs (Nat.le_add_right t j) hx (d-j)).mp
    (by rw [Nat.add_assoc,Nat.add_sub_of_le (by omega)];exact he)
  rw [Nat.mod_eq_of_lt (by omega)] at hp
  omega

theorem check_cycle (hm : 0<m) (hl : v.Legit) (hs : delay m<63) :
    findPhase (marks v) t m=true ↔ Span.SignalCycle v.s v.a v.b v.c v.d t (delay m) := by
  rw [findPhase_iff hm hl]
  exact ⟨Phased.cycle,phased_of_cycle hl (by unfold delay;omega) hs⟩

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.findPhase_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Phased.cycle
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.phased_of_cycle
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.check_cycle
