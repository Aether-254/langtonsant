import StrataDensity

/-!
# Ordering the sites of an arbitrary initial board by first query

Every natural number is the index of exactly one first visit.
There is no assumption of finite support, drift, or permanent
departure from any single cell.
-/
namespace LangtonsAnt.Pigment.Chronicle
open Strata Ledger Fuse Scribe
set_option maxHeartbeats 0
variable {s : State} {i j k m n : Nat} {p : Point}

def fresh (s : State) (n : Nat) : Bool :=
  (List.range n).all fun j => decide ((run s j).pos≠(run s n).pos)

theorem fresh_iff : fresh s n=true ↔ First s n := by
  simp only [fresh,List.all_eq_true,List.mem_range,decide_eq_true_eq,First]

def sites (s : State) : Nat → List Point
  | 0 => []
  | n+1 => if fresh s n then (run s n).pos::sites s n else sites s n

def total (s : State) (n : Nat) := (sites s n).length

theorem mem_sites : p∈sites s n ↔ Query s n p := by
  induction n with
  | zero => simp [sites,Query]
  | succ n ih =>
    rw [sites,query_succ]
    split
    · rw [List.mem_cons,ih,or_comm]
      exact or_congr_right eq_comm
    rename_i a
    rw [ih]
    constructor
    · exact Or.inl
    rintro (y|rfl)
    · exact y
    exact Classical.byContradiction (fun h => a (fresh_iff.mpr (first_iff.mpr h)))

theorem distinct_sites (s : State) (n : Nat) : (sites s n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [sites]
    split
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun a => first_iff.mp (fresh_iff.mp h) (mem_sites.mp a),ih⟩
    exact ih

theorem advance (s : State) (n : Nat) :
    total s (n+1)=total s n + if fresh s n then 1 else 0 := by
  unfold total
  rw [sites]
  split <;> simp

theorem mono (s : State) (h : m≤n) : total s m≤total s n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [advance];omega

theorem pace (s : State) (n : Nat) : total s n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [advance];split <;> omega

theorem increase (a : First s i) (l : i<j) : total s i<total s j := by
  have z := mono s (show i+1≤j from l)
  rw [advance,ite_eq_left (fresh_iff.mpr a)] at z
  exact z

theorem unique (a : First s i) (b : First s j) (h : total s i=total s j) : i=j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact (Nat.ne_of_lt (increase a l) h).elim
  · exact l
  exact (Nat.ne_of_lt (increase b l) h.symm).elim

theorem by_time (a : k<total s n) : ∃ i<n, First s i ∧ total s i=k := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ a).elim
  | succ n ih =>
    by_cases h : k<total s n
    · obtain ⟨i,l,b,t⟩ := ih h
      exact ⟨i,by omega,b,t⟩
    rw [advance] at a
    split at a
    · rename_i e
      exact ⟨n,Nat.lt_succ_self _,fresh_iff.mp e,by omega⟩
    omega

theorem unbounded (s : State) (k : Nat) : ∃ n, k≤total s n := by
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n,l⟩ := ih
    obtain ⟨j,u⟩ := escapes_finite_set s (sites s n)
    obtain ⟨i,e,v⟩ := exists_first_nat (fun i => (run s i).pos=(run s j).pos) ⟨j,rfl⟩
    have a : First s i := fun t b w => v t b (w.trans e)
    have m : n≤i := Nat.le_of_not_lt (fun b => u (mem_sites.mpr ⟨i,b,e⟩))
    exact ⟨i+1,Nat.lt_of_le_of_lt (Nat.le_trans l (mono s m)) (increase a (Nat.lt_succ_self _))⟩

theorem occurs (s : State) (k : Nat) : ∃ i, First s i ∧ total s i=k := by
  obtain ⟨n,z⟩ := unbounded s (k+1)
  obtain ⟨i,_,t,a⟩ := by_time z
  exact ⟨i,t,a⟩

#print axioms mem_sites
#print axioms distinct_sites
#print axioms pace
#print axioms unique
#print axioms by_time
#print axioms unbounded
#print axioms occurs
end LangtonsAnt.Pigment.Chronicle
