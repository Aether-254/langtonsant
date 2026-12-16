import QuietTube

/-!
# Occupation of newly black sites

Count only points initially white and black in the current
snapshot. Their set is finite even on an arbitrary initial board.
The area sum uses the half-open interval of snapshots [a,z).
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Tubes
open BoardTrace (coord)

def newInk (s : State) (m : Nat) :=
  (unique ((List.range m).map (fun i => (run s i).pos))).filter
    (fun p => !s.board p && (run s m).board p)

def stripe (s : State) (b : Bool) (X : Int) (m : Nat) :=
  ((newInk s m).filter (fun p => decide (coord b p=X))).length

def area (f : Nat → Nat) (a z : Nat) :=
  ((List.range (z-a)).map (fun i => f (a+i))).sum

variable {s : State} {b : Bool} {X : Int} {p q : Point} {m a z y t k : Nat}
  {f g : Nat → Nat}

theorem nodup (s : State) (m : Nat) : (newInk s m).Nodup := (nodup_unique _).filter _

theorem member : p∈newInk s m ↔ s.board p=false ∧ (run s m).board p=true := by
  simp only [newInk,List.mem_filter,mem_unique,List.mem_map,List.mem_range,
    Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · exact fun h => h.2
  · rintro ⟨hw,hb⟩
    obtain ⟨i,hi,he⟩ := Loans.origin hw hb
    exact ⟨⟨i,hi.1,he⟩,hw,hb⟩

theorem one (hf : Loans.Fresh s b X) (hx : coord b p=X)
    (hb : (run s m).board p=true) : 1≤stripe s b X m := by
  have hh : p∈(newInk s m).filter (fun p => decide (coord b p=X)) :=
    List.mem_filter.mpr ⟨member.mpr ⟨hf _ hx,hb⟩,decide_eq_true hx⟩
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem hh)

theorem two (hf : Loans.Fresh s b X) (hp : coord b p=X) (hq : coord b q=X)
    (hne : p≠q) (ha : (run s m).board p=true) (hb : (run s m).board q=true) :
    2≤stripe s b X m := by
  have hd : [p,q].Nodup := by simp [hne]
  apply hd.length_le_of_subset
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact List.mem_filter.mpr ⟨member.mpr ⟨hf _ hp,ha⟩,decide_eq_true hp⟩
  rcases List.mem_singleton.mp hx with rfl
  exact List.mem_filter.mpr ⟨member.mpr ⟨hf _ hq,hb⟩,decide_eq_true hq⟩

theorem append (f : Nat → Nat) (ha : a≤y) (hz : y≤z) :
    area f a z=area f a y+area f y z := by
  unfold area
  rw [show z-a=y-a+(z-y) by omega,List.range_add,List.map_append,List.sum_append,
    List.map_map]
  simp only [Function.comp_def,←Nat.add_assoc,Nat.add_sub_of_le ha]

theorem subwindow (f : Nat → Nat) (ha : a≤t) (ht : t≤y) (hy : y≤z) :
    area f t y≤area f a z := by
  rw [append f ha (by omega : t≤z),append f ht hy]
  omega

theorem add (f g : Nat → Nat) (a z : Nat) :
    area (fun m => f m+g m) a z=area f a z+area g a z := by
  unfold area
  induction List.range (z-a) with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih];omega

theorem compare (h : ∀ m, f m≤g m) (a z : Nat) :
    area f a z≤area g a z := by
  unfold area
  induction List.range (z-a) with
  | nil => exact Nat.le_refl _
  | cons i l ih => exact Nat.add_le_add (h _) ih

theorem lower (h : ∀ m, a≤m → m<z → k≤f m) :
    k*(z-a)≤area f a z := by
  have aux (d : Nat) (hd : d≤z-a) :
      k*d≤((List.range d).map (fun i => f (a+i))).sum := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.mul_succ,List.range_succ,List.map_append,List.sum_append,
        List.map_singleton,List.sum_singleton]
      exact Nat.add_le_add (ih (by omega)) (h _ (by omega) (by omega))
  exact aux _ (Nat.le_refl _)

end LangtonsAnt.BlackCountBound.Sluice.Tubes
