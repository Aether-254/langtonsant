import MaskOrbit

/-!
# Finite global occurrence and a synthesized seed for any prescribed mask
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks

def probe (l : List Bool) (r : Nat) : Bool :=
  let q := l.length
  let t := stamp q (l.idxOf true)
  let v := boxed (start q r)
  (List.range q).all (fun i => lamp v (t+i) == l[i]?.getD false) && detects v t q

/-- The empty list and every all-zero list are rejected before searching. -/
def pick (l : List Bool) : Option Nat :=
  if l.contains true then (List.range (budget l.length)).find? (probe l) else none

def verdict (l : List Bool) : Bool := (pick l).isSome

variable {l : List Bool} {r : Nat}

theorem probe_iff (hq : 0<l.length) :
    probe l r=true ↔ Pattern (boxed (start l.length r)) (stamp l.length (l.idxOf true)) l := by
  simp only [probe,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq,
    detects_iff (boxed_legit _),pattern_iff hq]
  exact and_comm

theorem picked (h : pick l=some r) :
    0<l.length ∧ r<budget l.length ∧ (start l.length r).black.length≤memory l.length ∧
    (boxed (start l.length r)).Legit ∧
    Pattern (boxed (start l.length r)) (stamp l.length (l.idxOf true)) l := by
  unfold pick at h
  split at h
  · next hm =>
    have hq : 0<l.length := List.length_pos_of_mem (List.contains_iff_mem.mp hm)
    exact ⟨hq,List.mem_range.mp (List.mem_of_find?_eq_some h),start_size _ _,boxed_legit _,
      (probe_iff hq).mp (List.find?_some h)⟩
  contradiction

theorem verdict_iff (l : List Bool) : verdict l=true ↔ Occurs l := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hq,_,_,hl,hp⟩ := picked hr
    exact ⟨hq,_,_,hl,hp⟩
  intro h
  have hd := List.idxOf_lt_length_iff.mpr h.mark
  have ha : l[l.idxOf true]?.getD false=true := by
    rw [List.getElem?_eq_getElem hd,List.getElem_idxOf hd];rfl
  obtain ⟨r,hr,_,_,_,_,_,_,_,he⟩ := (occurs_iff_seeded hd ha).mp h
  rw [verdict,pick,ite_eq_left (List.contains_iff_mem.mpr h.mark),List.find?_isSome]
  exact ⟨r,List.mem_range.mpr hr,(probe_iff h.1).mpr he⟩

theorem no_mark (h : true∉l) : pick l=none ∧ ¬Occurs l := by
  exact ⟨ite_eq_right (fun hm => h (List.contains_iff_mem.mp hm)),fun ha => h ha.mark⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.probe_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.picked
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.verdict_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.no_mark
