import JunctionSpan

/-!
# A mixed cross-duration bound

The four arm terms have degree depth(W)+2 in the span. The junction
term is one degree lower. The exterior count occurs only linearly.
-/

namespace LangtonsAnt.RangePower.Junction
open Mouth (tally tally_mono tally_le)
open Mouth.Local (depth)
open Picket.Time (tally_rotation)
noncomputable section

def panel (X Y : Int) (W : Nat) :=
  (List.range W).flatMap (fun i : Nat => (List.range W).map (fun j : Nat => (X+i,Y+j)))

theorem panel_length (X Y : Int) (W : Nat) : (panel X Y W).length = W*W := by
  have hh (xs : List Nat) :
      (xs.flatMap (fun i : Nat =>
        (List.range W).map (fun j : Nat => (X+i,Y+j)))).length = xs.length*W := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
        List.length_cons,Nat.succ_mul xs.length,Nat.add_comm]
  rw [panel,hh,List.length_range]

variable {X Y : Int} {W n D : Nat} {s : State} {p : Point}

theorem in_panel (hp : hub X Y W p) : p∈panel X Y W := by
  unfold hub stripe at hp
  unfold panel
  refine List.mem_flatMap.mpr ⟨(p.1-X).toNat,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨(p.2-Y).toNat,List.mem_range.mpr (by omega),?_⟩⟩
  apply Prod.ext <;> dsimp only <;> omega

def reach (X Y : Int) (W : Nat) (d : Direction) (p : Point) :=
  cut X Y W d ≤ (rotatePoint d p).2

theorem arm_eq (X Y : Int) (W : Nat) (d : Direction) (s : State) (n : Nat) :
    armMass X Y W d s n = tally (reach X Y W d) s n :=
  tally_rotation d _ s n

theorem partition (X Y : Int) (W : Nat) (s : State) (n : Nat) :
    n ≤ load (panel X Y W) s n +
      (armMass X Y W .north s n + armMass X Y W .east s n +
       armMass X Y W .south s n + armMass X Y W .west s n) := by
  let F := reach X Y W
  let G := fun p => F .north p ∨ F .east p
  let H := fun p => F .south p ∨ F .west p
  have ht := tally_le (f:=G) (g:=F .north) (h:=F .east) (fun _ h => h) s n
  have hu := tally_le (f:=H) (g:=F .south) (h:=F .west) (fun _ h => h) s n
  have hr := tally_le (f:=fun p => ¬hub X Y W p) (g:=G) (h:=H) (by
    intro p hp
    obtain ⟨d,hd⟩ := side hp
    cases d
    · exact Or.inl (Or.inl hd)
    · exact Or.inl (Or.inr hd)
    · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr hd)) s n
  have ha : n ≤ load (panel X Y W) s n + tally (fun p => ¬hub X Y W p) s n := by
    have hh (m : Nat) : tally (fun _ => True) s m = m := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Mouth.tally_end,ih,ite_eq_left trivial]
    conv => lhs;rw [←hh n]
    exact tally_le (f:=fun _ => True) (fun p _ => (Classical.em (hub X Y W p)).imp_left in_panel) _ _
  rw [arm_eq,arm_eq,arm_eq,arm_eq]
  exact Nat.le_trans ha (Nat.add_le_add_left (Nat.le_trans hr
    (by rw [Nat.add_assoc (_+_)];exact Nat.add_le_add ht hu)) _)

def exactCost (W D E : Nat) :=
  4*(rowPrice W D E*(4*D+1)) + 2*((4*rowPrice W D E+4)*3^W)*(W*W)

theorem integrated (X Y : Int) (W : Nat) (h : Spans s n D) :
    n+8*(W*W) ≤ exactCost W D (leaks X Y W s n) := by
  have hc := add_up (a:=1) (v:=8) (s:=s) (n:=n) (fun p => by
    rw [Nat.one_mul];exact siteCost X Y W h p) (panel X Y W)
  rw [Nat.one_mul,panel_length] at hc
  have := partition X Y W s n
  have := armCost X Y W .north h
  have := armCost X Y W .east h
  have := armCost X Y W .south h
  have := armCost X Y W .west h
  unfold exactCost
  omega

def priceSpan (W D E : Nat) :=
  (16*D+4+16*(W*W)*3^W)*rowPrice W D E

theorem simplify (W D E : Nat) : exactCost W D E ≤ priceSpan W D E := by
  let P := rowPrice W D E
  have hp : 0<P := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hh := Nat.mul_le_mul_right (W*W)
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (3^W) (by omega : 4*P+4≤8*P)))
  have he : 2*(8*P*3^W)*(W*W) = 16*(W*W)*3^W*P := by
    rw [show (16:Nat)=2*8 by decide];ac_rfl
  rw [he] at hh
  rw [priceSpan,Nat.add_mul]
  apply Nat.add_le_add _ hh
  rw [show 16*D+4=4*(4*D+1) by omega]
  exact Nat.le_of_eq (by ac_rfl)

theorem duration (X Y : Int) (W : Nat) (h : Spans s n D) :
    n ≤ priceSpan W D (leaks X Y W s n) :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (integrated X Y W h) (simplify _ _ _))

end
end LangtonsAnt.RangePower.Junction
