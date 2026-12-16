import StrideChoice

/-!
# A second total mask solver with the weighted candidate bound
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

def admissible (l : List Bool) (b : Nat) :=
  let a := (offsets l b).length
  let p := half l.length
  21*a≤p ∧ (0<a → a%2=p%2)

def allowed (l : List Bool) (b : Nat) : Bool :=
  let a := (offsets l b).length
  let p := half l.length
  decide (21*a≤p ∧ (0<a → a%2=p%2))

def test (l : List Bool) (r : Nat) : Bool :=
  let p := half l.length
  let a := fee l
  let t := reset p a (anchor l)
  let v := boxed (seed p a r)
  (List.range l.length).all (fun i => lamp v (t+i)==l[i]?.getD false) && detects v t l.length

def select (l : List Bool) : Option Nat :=
  if l.contains true && allowed l 0 && allowed l 1 then
    (List.range (limit (half l.length) (fee l))).find? (test l)
  else none

def decision (l : List Bool) := (select l).isSome

variable {l : List Bool} {r : Nat}

theorem price (h : Occurs l) (b : Nat) : admissible l b := by
  unfold admissible
  by_cases ha : 0<(offsets l b).length
  · obtain ⟨i,hi⟩ := List.length_pos_iff_exists_mem.mp ha
    obtain ⟨hd,hm⟩ := List.mem_filter.mp hi
    rw [Bool.and_eq_true,decide_eq_true_eq] at hm
    have hr := witness h (List.mem_range.mp hd) hm.1
    rw [speed,hm.2] at hr
    exact ⟨hr.2.1,fun _ => hr.2.2.1⟩
  simp only
  omega

theorem allowed_iff (l : List Bool) (b : Nat) : allowed l b=true ↔ admissible l b :=
  by simp only [allowed,admissible,decide_eq_true_eq]

theorem test_iff (hq : 0<l.length) :
    test l r=true ↔ Pattern (boxed (seed (half l.length) (fee l) r))
        (reset (half l.length) (fee l) (anchor l)) l := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq,
    detects_iff (boxed_legit _),pattern_iff hq]
  exact and_comm

theorem selected (h : select l=some r) :
    let p := half l.length
    let a := fee l
    0<l.length ∧ r<limit p a ∧ (seed p a r).black.length≤window p a ∧
      (boxed (seed p a r)).Legit ∧ Pattern (boxed (seed p a r)) (reset p a (anchor l)) l := by
  unfold select at h
  split at h
  · next hm =>
    rw [Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem] at hm
    have hq := List.length_pos_of_mem hm.1.1
    exact ⟨hq,List.mem_range.mp (List.mem_of_find?_eq_some h),seed_size _ _ _,boxed_legit _,
      (test_iff hq).mp (List.find?_some h)⟩
  contradiction

theorem decision_iff (l : List Bool) : decision l=true ↔ Occurs l := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hq,_,_,hl,hp⟩ := selected hr
    exact ⟨hq,_,_,hl,hp⟩
  intro h
  have ha : (l.contains true && allowed l 0 && allowed l 1)=true := by
    rw [Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem,allowed_iff,allowed_iff]
    exact ⟨⟨h.mark,price h 0⟩,price h 1⟩
  obtain ⟨_,_,_,r,hr,_,_,_,_,_,_,_,_,he⟩ := heaviest h
  rw [decision,select,ite_eq_left ha,List.find?_isSome]
  exact ⟨r,List.mem_range.mpr hr,(test_iff h.1).mpr he⟩

theorem agrees (l : List Bool) : decision l=verdict l := by
  rw [Bool.eq_iff_iff,decision_iff,verdict_iff]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.price
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.allowed_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.test_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.selected
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.decision_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.agrees
