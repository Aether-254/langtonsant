import MooringBoard

/-!
# Exact number of strict interior cuts

The knots are distinct. A positive rightward extent r has
one more stretch than the number of distinct active interior
columns. Zero extent instead has no stretches.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

theorem Chain.above {ds : List Nat} (h : Chain s N U ds) :
    ∀ A∈knots U ds, U<A := by
  induction ds generalizing U with
  | nil => simp [knots]
  | cons n ds ih =>
    rw [Chain] at h
    have y := h.1
    rw [knots]
    split
    · simp
    intro A e
    rcases List.mem_cons.mp e with v|v
    · omega
    have z := ih h.2.2 A v
    omega

theorem Chain.nodup {ds : List Nat} (h : Chain s N U ds) :
    (knots U ds).Nodup := by
  induction ds generalizing U with
  | nil => exact List.nodup_nil
  | cons n ds ih =>
    rw [Chain] at h
    rw [knots]
    split
    · exact List.nodup_nil
    exact List.nodup_cons.mpr ⟨fun y => Int.lt_irrefl _ (h.2.2.above _ y),ih h.2.2⟩

theorem knot_length (U : Int) (ds : List Nat) (v : ds≠[]) :
    (knots U ds).length+1=ds.length := by
  induction ds generalizing U with
  | nil => contradiction
  | cons n ds ih =>
    rw [knots]
    split
    next h => rw [h];rfl
    next h => rw [List.length_cons,ih _ h,List.length_cons]

theorem identified (v : ∀ k≤N, x s k≤x s i) (m : i≤N) :
    U∈knots s.pos.1 (gaps s N (gain s i)) ↔ U∈front s N := by
  rw [lateral,front_iff]
  have b : s.pos.1≤x s i := v 0 (Nat.zero_le _)
  unfold gain
  constructor
  · rintro ⟨a,z,y⟩
    exact ⟨a,z,i,m,by omega⟩
  rintro ⟨a,z,j,l,y⟩
  have w := v j l
  exact ⟨a,z,by omega⟩

theorem pieces (v : ∀ k≤N, x s k≤x s i) (m : i≤N) :
    (gaps s N (gain s i)).length =
      if gain s i=0 then 0 else (front s N).length+1 := by
  split
  next h => rw [h];rfl
  next h =>
    let ds := gaps s N (gain s i)
    have a : knots s.pos.1 ds ⊆ front s N := fun _ z => (identified v m).mp z
    have b : front s N ⊆ knots s.pos.1 ds := fun _ z => (identified v m).mpr z
    have c := (show Chain s N s.pos.1 ds from scanned _ _ _ _).nodup.length_le_of_subset a
    have d := (show (front s N).Nodup from distinct _).length_le_of_subset b
    have z := knot_length s.pos.1 ds (fun g => h (plan_empty.mp g))
    change ds.length=(front s N).length+1
    omega

#print axioms Chain.above
#print axioms Chain.nodup
#print axioms knot_length
#print axioms identified
#print axioms pieces
end LangtonsAnt.Foreland.Mooring
