import TilesCoincide
import PaletteRadius

/-!
# Transport a finite marker script into an arbitrary entry frame

A quiet lead of k blocks keeps every added marker at least 4+2k
units from the entry point. Translation and rotation are applied
to the markers on the initial board, not as later edits.
-/
namespace LangtonsAnt.Pigment.Buoy
open Tiles Palette
set_option maxHeartbeats 760000
variable {f : FiniteState} {r : Direction} {o p q : Point} {k K : Nat} {xs : List Bool}

def script (k : Nat) (xs : List Bool) := List.replicate k false ++ xs

theorem count (k : Nat) (xs : List Bool) :
    (script k xs).count true=xs.count true := by
  simp [script,List.count_replicate]

theorem length (k : Nat) (xs : List Bool) :
    (script k xs).length=k+xs.length := by simp [script]

theorem displaced (h : p∈cells (script k xs)) :
    p.1≤-4-2*(k:Int) ∧ p.2≤-4-2*(k:Int) := by
  induction k generalizing p with
  | zero => simpa only [Int.ofNat_zero,Int.mul_zero,Int.sub_zero] using far h
  | succ k ih =>
    simp only [script,List.replicate_succ,List.cons_append,member,Bool.false_eq_true,
      false_and,false_or] at h
    have a := ih h
    simp only [subPoint,jump,Bool.false_eq_true,↓reduceIte] at a
    omega

def place (r : Direction) (o p : Point) := addPoint o (rotatePoint r p)
def patch (r : Direction) (o : Point) (k : Nat) (xs : List Bool) :=
  (cells (script k xs)).map (place r o)
def add (f : FiniteState) (r : Direction) (o : Point) (k : Nat) (xs : List Bool) :=
  { f with black:=f.black++patch r o k xs }

theorem place_inj (e : place r o p=place r o q) : p=q := by
  have a := congrArg (fun z => rotatePoint (inverseRotation r) (subPoint z o)) e
  simpa only [place,subPoint_addPoint,rotatePoint_inverse] using a

theorem here : place r o p∈patch r o k xs ↔ p∈cells (script k xs) := by
  constructor
  · intro h
    obtain ⟨z,m,e⟩ := List.mem_map.mp h
    exact place_inj e ▸ m
  exact fun h => List.mem_map.mpr ⟨_,h,rfl⟩

theorem price (r : Direction) (o : Point) (k : Nat) (xs : List Bool) :
    (patch r o k xs).length=xs.count true := by
  rw [patch,List.length_map,size,count]

theorem distinct (r : Direction) (o : Point) (k : Nat) (xs : List Bool) :
    (patch r o k xs).Nodup := by
  apply (Tiles.distinct _).map
  exact fun _ _ d e => d (place_inj e)

theorem triangle (p q : Point) : norm q ≤ norm p + norm (addPoint p q) := by
  have one (x y : Int) : y.natAbs≤x.natAbs+(x+y).natAbs := by omega
  unfold norm
  exact Nat.max_le.mpr ⟨Nat.le_trans (one p.1 q.1)
    (Nat.add_le_add (Nat.le_max_left ..) (Nat.le_max_left ..)),
    Nat.le_trans (one p.2 q.2)
    (Nat.add_le_add (Nat.le_max_right ..) (Nat.le_max_right ..))⟩

theorem outside (l : norm o+K≤k) (m : p∈patch r o k xs) : K<norm p := by
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp m
  have a := (displaced h).1
  have b := triangle o (rotatePoint r q)
  rw [norm_rotate] at b
  have c : q.1.natAbs≤norm q := Nat.le_max_left ..
  unfold place
  omega

def ink (r : Direction) (o : Point) (k : Nat) (xs : List Bool) : Board :=
  fun z => decide (z∈patch r o k xs)

theorem transport (s : State) (r : Direction) (o : Point) (k : Nat) (xs : List Bool) :
    normalize r o (perturb (ink r o k xs) s) =
      perturb (mask (script k xs)) (normalize r o s) := by
  have iv : inverseRotation (inverseRotation r)=r := by cases r <;> rfl
  have ident (x : Point) : subPoint (rotatePoint r x) (negPoint o)=place r o x := by
    apply Prod.ext <;> simp only [subPoint,negPoint,place,addPoint] <;> omega
  simp only [normalize,rotateState,translate,perturb,iv,ident,ink,here,mask]

#print axioms displaced
#print axioms here
#print axioms price
#print axioms distinct
#print axioms outside
#print axioms transport
end LangtonsAnt.Pigment.Buoy
