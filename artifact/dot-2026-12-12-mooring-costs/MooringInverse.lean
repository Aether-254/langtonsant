import MooringMinimum

/-!
# Invert a crossing budget into the least number of cuts

All divisions are integer floors, with no zero denominator.
Needed counts strict interior cuts, not stretches. The
additional condition r≤f cannot be dropped.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

variable {r m f c : Nat} {ds : List Nat}

def needed (r f : Nat) :=
  max (2*r-f-1) (max ((3*r-f-1)/3) (max ((4*r-f-1)/6)
    (max ((5*r-f-1)/12) (max ((7*r-f-1)/28) ((11*r-f-1)/80)))))

theorem floor_cut (z : Nat) (h : 0<d) :
    z-d*(c+1)≤f ↔ (z-f-1)/d≤c := by
  rw [show (z-f-1)/d≤c ↔ (z-f-1)/d<c+1 from Nat.lt_succ_iff.symm,
    Nat.div_lt_iff_lt_mul h,Nat.mul_comm (c+1)]
  have p : 0<d*(c+1) := Nat.mul_pos h (Nat.succ_pos _)
  omega

theorem invert :
    tariff r (c+1)≤f ↔ r≤f ∧ needed r f≤c := by
  simp only [tariff,needed,Nat.max_le]
  rw [show 2*r-(c+1)≤f ↔ 2*r-f-1≤c by omega,
    floor_cut _ (show 0<3 by decide),floor_cut _ (show 0<6 by decide),
    floor_cut _ (show 0<12 by decide),floor_cut _ (show 0<28 by decide),
    floor_cut _ (show 0<80 by decide)]

theorem more (h : i≤j) : tariff r j ≤ tariff r i := by
  apply cap.mpr
  intro b d l
  have y := cap.mp (Nat.le_refl (tariff r i)) _ _ l
  exact Nat.le_trans y (Nat.add_le_add_left (Nat.mul_le_mul_left d h) _)

theorem possible (h : r≤f) (e : 0<r) : needed r f+1≤r := by
  have t : tariff r (r-1+1)≤f := by
    rw [Nat.sub_add_cancel e]
    simp only [tariff,Nat.max_le]
    omega
  have y := invert.mp t
  omega

theorem Split.cuts (q : Split r m ds) (y : (ds.map fee).sum≤f) :
    r≤f ∧ needed r f≤m-1 := by
  have e := (minimum q.valid).2 ds q
  exact invert.mp (Nat.le_trans (more (by omega : m≤m-1+1)) (Nat.le_trans e y))

theorem fewest (h : r≤f) :
    ∃ m ds, Split r m ds ∧ m-1=needed r f ∧ (ds.map fee).sum≤f := by
  by_cases z : r=0
  · subst r
    refine ⟨0,[],by simp [Split],?_,Nat.zero_le _⟩
    simp [needed]
  have a : Allowed r (needed r f+1) := .inr ⟨Nat.succ_pos _, possible h (by omega)⟩
  obtain ⟨ds,q,y⟩ := (minimum a).1
  exact ⟨_,ds,q,rfl,Nat.le_trans (Nat.le_of_eq y) (invert.mpr ⟨h,Nat.le_refl _⟩)⟩

theorem affordable :
    (∃ m ds, Split r m ds ∧ m-1≤c ∧ (ds.map fee).sum≤f) ↔ r≤f ∧ needed r f≤c := by
  constructor
  · rintro ⟨m,ds,q,e,y⟩
    have t := q.cuts y
    exact ⟨t.1,Nat.le_trans t.2 e⟩
  rintro ⟨h,e⟩
  obtain ⟨m,ds,q,t,y⟩ := fewest h
  exact ⟨m,ds,q,by omega,y⟩

theorem exact_size (a : Allowed r m) :
    (∃ ds, Split r m ds ∧ (ds.map fee).sum≤f) ↔ r≤f ∧ needed r f≤m-1 := by
  constructor
  · rintro ⟨ds,q,y⟩
    exact q.cuts y
  intro h
  obtain ⟨ds,q,e⟩ := (minimum a).1
  refine ⟨ds,q,?_⟩
  rw [e]
  rcases a with ⟨rfl,rfl⟩|⟨p,_⟩
  · exact Nat.zero_le _
  have y := invert.mpr h
  rw [Nat.sub_add_cancel p] at y
  exact y

#print axioms floor_cut
#print axioms invert
#print axioms more
#print axioms possible
#print axioms Split.cuts
#print axioms fewest
#print axioms affordable
#print axioms exact_size
end LangtonsAnt.Foreland.Mooring
