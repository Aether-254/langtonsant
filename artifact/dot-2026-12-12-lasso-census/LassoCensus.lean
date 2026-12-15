import LassoInventory
import FreshPrice

/-!
# Exact spatial recurrence and a radius-independent census

For a realizable lasso, one complete drift stride of radius
adds exactly as many visited sites as a late period adds fresh
sites. Count the queried sites, not the number of queries.
-/
namespace LangtonsAnt.Oblique.Clock.Lasso
open Ink Growth Survey Chord Chord.Tripod

def sites (u w : List Bool) (R : Nat) :=
  let T := u.length
  let P := w.length
  let v := velocity u w
  let ph := phases u w
  (square (0,0) R).filter fun p =>
    (ph.filterMap (slot T P v p)).any fun _ => true

def volume (u w : List Bool) (R : Nat) := (sites u w R).length
def area (R : Nat) := (2*R+1)*(2*R+1)
def threshold (u w : List Bool) := cutoff (radius u w) (velocity u w)
def width (u w : List Bool) := speed (velocity u w)
def delta (u w : List Bool) :=
  let J := threshold u w
  volume u w (J+width u w)-volume u w J

variable {s : State} {u w : List Bool} {p : Point} {R n : Nat}

theorem sites_iff : p∈sites u w R ↔ Near (0,0) p R ∧ live u w p=true := by
  change p∈(square (0,0) R).filter (live u w) ↔ _
  rw [List.mem_filter,square_iff]

theorem square_size (R : Nat) : (square (0,0) R).length=area R := by
  let f := fun (i : Nat) => (List.range (2*R+1)).map fun (j : Nat) =>
    ((0:Int)+(i:Int)-R,(0:Int)+(j:Int)-R)
  have aux (xs : List Nat) : (xs.flatMap f).length=xs.length*(2*R+1) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
        Nat.add_mul xs.length 1,Nat.one_mul,Nat.add_comm]
      simp only [f,List.length_map,List.length_range]
  have he := aux (List.range (2*R+1))
  rw [List.length_range] at he
  exact he

theorem partition (u w : List Bool) (R : Nat) :
    volume u w R+(holes u w R).length=area R := by
  have pair (xs : List Point) :
      (xs.filter (live u w)).length+(xs.filter (fun p => !live u w p)).length=xs.length := by
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      cases hv : live u w p <;> simp [hv] <;> omega
  exact (pair (square (0,0) R)).trans (square_size R)

theorem Source.census (h : Source u w s) (hc : Covered s R n) :
    volume u w R=tally s R n := by
  have he (p : Point) : p∈sites u w R ↔ p∈arrivals s (inside s R) n := by
    rw [sites_iff,h.live,arrivals_iff,inside_iff,h.origin]
    constructor
    · rintro ⟨hr,i,rfl⟩
      rw [←h.origin] at hr
      exact ⟨hc i hr,h.origin ▸ hr⟩
    · rintro ⟨⟨i,_,hi⟩,hr⟩
      exact ⟨hr,i,hi⟩
  have hd : (sites u w R).Nodup := (square_distinct (0,0) R).filter _
  exact Nat.le_antisymm (hd.length_le_of_subset (fun _ e => (he _).mp e))
    ((Survey.unique s _ n).length_le_of_subset (fun _ e => (he _).mpr e))

def entry (u w : List Bool) :=
  u.length+w.length*Growth.blocks (radius u w) (velocity u w)

theorem Source.increment (h : Source u w s) (hr : threshold u w≤R) :
    volume u w (R+width u w)=volume u w R+gain s (entry u w) w.length := by
  let n := lateDeadline R u.length w.length (u++w)
  have hc : Covered s R n :=
    (late_iff h.period h.highway
      (fun j hj => h.tape.shows j (by rwa [List.length_append]))).mp (Nat.le_refl n)
  have g := gate h.nonzero (radius u w)
  have hn : entry u w≤n := by
    apply Nat.le_of_not_lt
    intro he
    apply missed h.period h.highway h.base g hr
    intro i hi
    obtain ⟨j,hj,hp⟩ := hc i hi
    exact ⟨j,Nat.lt_trans hj he,hp⟩
  have hs : radius u w≤R :=
    Nat.le_trans (Nat.le_add_right _ _) hr
  have hd := (covered_shift h.period h.highway h.base g hs hn).mpr hc
  unfold width
  rw [h.census hd,h.census hc]
  exact spatial h.period h.highway h.base g hr hn

theorem Source.delta_eq (h : Source u w s) :
    delta u w=gain s (entry u w) w.length := by
  simp only [delta,h.increment (Nat.le_refl (threshold u w)),Nat.add_sub_cancel_left]

theorem bounds (h : Realizable u w) :
    0<width u w ∧ width u w≤stride (velocity u w) ∧
    stride (velocity u w)≤delta u w ∧ delta u w≤w.length := by
  have hs := build h
  rw [hs.delta_eq]
  refine ⟨speed_pos hs.nonzero,?_,
    perimeter h.1 hs.highway hs.base (gate hs.nonzero _),Survey.price _ _ _⟩
  unfold width speed stride
  omega

theorem recurrence (h : Realizable u w) (hr : threshold u w≤R) :
    volume u w (R+width u w)=volume u w R+delta u w := by
  rw [(build h).delta_eq]
  exact (build h).increment hr

theorem growth (h : Realizable u w) (hr : threshold u w≤R) (k : Nat) :
    volume u w (R+width u w*k)=volume u w R+delta u w*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,recurrence (R:=R+width u w*k) h (by omega),ih,
      Nat.mul_succ,Nat.add_assoc]

#print axioms square_size
#print axioms partition
#print axioms Source.census
#print axioms Source.increment
#print axioms Source.delta_eq
#print axioms bounds
#print axioms recurrence
#print axioms growth
end LangtonsAnt.Oblique.Clock.Lasso

/-!
# Fast counts for large boxes

All geometric scans stay in radii ≤ threshold + width regardless
of the requested radius. The remaining work is integer arithmetic.
-/
namespace LangtonsAnt.Oblique.Clock.Lasso
open Ink Chord Chord.Tripod

def exactVolume (u w : List Bool) (R : Nat) :=
  let J := threshold u w
  let S := width u w
  if R<J then volume u w R
  else volume u w (J+(R-J)%S)+delta u w*((R-J)/S)

def spare (u w : List Bool) (R : Nat) := area R-exactVolume u w R

def quickMenu (u w : List Bool) (R : Nat) : Option (Nat × Nat) :=
  let f := seed u w
  if verify u w && small f R then some (f.black.length,f.black.length+spare u w R)
  else none

variable {u w : List Bool} {R N : Nat}

theorem exactVolume_eq (h : Realizable u w) :
    exactVolume u w R=volume u w R := by
  unfold exactVolume
  dsimp only
  split
  · rfl
  next hr =>
    have hi := growth h (Nat.le_add_right (threshold u w) ((R-threshold u w)%width u w))
      ((R-threshold u w)/width u w)
    rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le (by omega)] at hi
    exact hi.symm

theorem spare_eq (h : Realizable u w) : spare u w R=(holes u w R).length := by
  rw [spare,exactVolume_eq h,←partition u w R,Nat.add_sub_cancel_left]

theorem spare_growth (h : Realizable u w) (hr : threshold u w≤R) (k : Nat) :
    spare u w (R+width u w*k)+volume u w R+delta u w*k=area (R+width u w*k) := by
  rw [spare_eq h,Nat.add_assoc,←growth h hr k,Nat.add_comm]
  exact partition _ _ _

theorem quick_eq : quickMenu u w R=menu u w R := by
  by_cases h : Realizable u w
  · simp only [quickMenu,menu,spare_eq h]
  · simp [quickMenu,menu,verify_iff,h]

theorem quick_spec :
    Attains u w R N ↔ ∃ a b, quickMenu u w R=some (a,b) ∧ a≤N ∧ N≤b := by
  rw [quick_eq]
  exact menu_spec

#print axioms exactVolume_eq
#print axioms spare_eq
#print axioms spare_growth
#print axioms quick_eq
#print axioms quick_spec

#eval (threshold [] highwayWord,width [] highwayWord,delta [] highwayWord)
#eval exactVolume [] highwayWord 1000000
#eval quickMenu [] highwayWord 1000000
end LangtonsAnt.Oblique.Clock.Lasso
