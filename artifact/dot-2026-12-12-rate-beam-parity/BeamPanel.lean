import BeamParity

/-!
# A scanner taking only q and a finite list of untagged record bits
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Span

def length (q : Nat) := high 0 q+q

def panel (v : View) (T q : Nat) : List Bool :=
  (List.range (length q)).map fun n => lamp v (T+n)

def matching (q : Nat) (l : List Bool) : Bool :=
  (List.range (high 0 q)).all fun n => l[n+q]? == l[n]?

def diverse (q : Nat) (l : List Bool) : Bool :=
  (List.range q).any fun i => (List.range (2*q)).any fun j =>
    decide (i%2≠j%2) && (l[i]?.getD false) && (l[j]?.getD false)

def scan (q : Nat) (l : List Bool) : Bool :=
  (l.length==length q) && matching q l && diverse q l

variable {v : View} {T q i : Nat}

theorem high_add (T q : Nat) : high T q=T+high 0 q := by
  unfold high launch
  omega

theorem panel_at (v : View) (T : Nat) (h : i<length q) :
    (panel v T q)[i]?=some (lamp v (T+i)) := by
  rw [panel,List.getElem?_map,List.getElem?_range h]
  rfl

theorem matching_iff :
    matching q (panel v T q)=true ↔ Fits v T q (high T q) := by
  simp only [matching,List.all_eq_true,List.mem_range,beq_iff_eq,high_add T q]
  constructor
  · intro hm j ht hj
    have hh := hm (j-T) (by omega)
    rw [panel_at v T (by unfold length;omega),panel_at v T (by unfold length;omega),
      ←Nat.add_assoc,Nat.add_sub_of_le ht] at hh
    exact Option.some.inj hh
  intro hf i hi
  rw [panel_at v T (by unfold length;omega),panel_at v T (by unfold length;omega),←Nat.add_assoc]
  exact congrArg some (hf _ (by omega) (by omega))

theorem diverse_iff : diverse q (panel v T q)=true ↔ Mixed v T q := by
  have hu : 2*q≤length q := by unfold length high launch;omega
  simp only [diverse,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,j,hj,⟨hp,ha⟩,hb⟩
    rw [panel_at v T (by omega)] at ha hb
    exact ⟨i,hi,j,hj,hp,ha,hb⟩
  rintro ⟨i,hi,j,hj,hp,ha,hb⟩
  refine ⟨i,hi,j,hj,⟨hp,?_⟩,?_⟩
  · rw [panel_at v T (by omega)];exact ha
  rw [panel_at v T (by omega)];exact hb

theorem scan_iff (hl : v.Legit) :
    scan q (panel v T q)=true ↔ SignalCycle v.s v.a v.b v.c v.d T q ∧ Mixed v T q := by
  have hh : (panel v T q).length=length q := by simp [panel]
  rw [scan,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,and_iff_right hh,matching_iff,diverse_iff]
  exact ⟨fun h => ⟨(mixed_iff hl h.2).mpr h.1,h.2⟩,fun h => ⟨(mixed_iff hl h.2).mp h.1,h.2⟩⟩

theorem scan_odd (hl : v.Legit) (hq : q%2=1) :
    scan q (panel v T q)=true ↔ SignalCycle v.s v.a v.b v.c v.d T q := by
  rw [scan_iff hl]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  obtain ⟨i,hi,ha⟩ := marked h (by omega)
  refine ⟨i,hi,i+q,by omega,by omega,ha,?_⟩
  rw [←Nat.add_assoc]
  exact (Bool.eq_iff_iff.mp (h (T+i) (by omega))).mpr ha

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.high_add
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.panel_at
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.matching_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.diverse_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.scan_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.scan_odd
