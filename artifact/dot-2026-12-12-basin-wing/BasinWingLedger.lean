import BasinTierEndpoint

/-!
# Split the finite-column bill at the initial and terminal positions

Only the columns strictly between the starting coordinate X and the
endpoint X+d are needed. A ticket emitted by a dark point travels
only west, so any cost strictly east of X can use exclusively eastern
points. We keep the terminal column out of the query bill too; its
dark points may still pay earlier charges.
-/
namespace LangtonsAnt.Basin.Wing
open Tier Spray

def right (L : List Point) (X : Int) :=
  L.filter fun p => decide (X<p.1)

def left (L : List Point) (X : Int) :=
  L.filter fun p => decide (p.1<X)

def inner (L : List Point) (X Y : Int) :=
  L.filter fun p => decide (X<p.1 ∧ p.1<Y)

def wing (d R : Nat) := 3*(d-1)+2*(d-3)+R*(d-9)

theorem bill_inner (L : List Point) {X Y Z : Int} (hl : X<Z) (hu : Z<Y) :
    bill (inner L X Y) Z=bill L Z := by
  unfold inner bill
  rw [List.filter_filter]
  suffices (fun p : Point => decide (p.1=Z) && decide (X<p.1 ∧ p.1<Y)) =
      (fun p => decide (p.1=Z)) by rw [this]
  funext p
  by_cases h : p.1=Z <;> simp [h,hl,hu]

theorem stamps_right (D : List Point) (w : Nat) {X Z : Int} (hz : X<Z) :
    bill (stamps (right D X) w) Z=bill (stamps D w) Z := by
  induction D with
  | nil => rfl
  | cons p D ih =>
    by_cases h : X<p.1
    · simp only [right,stamps,List.filter_cons,h,decide_true,ite_true,List.flatMap_cons,
        bill_append] at ih ⊢
      rw [ih]
    · have hn : bill ((List.range w).map fun j : Nat => (p.1-(j:Int),p.2)) Z=0 := by
        unfold bill
        rw [List.filter_eq_nil_iff.mpr]
        · rfl
        intro u hu
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
        simp only [decide_eq_true_eq]
        omega
      simp only [right,stamps,List.filter_cons,h,decide_false,Bool.false_eq_true,ite_false,
        List.flatMap_cons,bill_append] at ih ⊢
      rw [hn, Nat.zero_add, ih]

theorem cash (L D : List Point) (R : Nat) {X Y Z : Int} (hl : X<Z) (hu : Z<Y) :
    bill (fund (inner L X Y) (right D X) R) Z=bill (fund L D R) Z := by
  rw [fund_bill,fund_bill,bill_inner L hl hu,
    stamps_right D 1 hl,stamps_right D 3 hl,stamps_right D 9 hl]

theorem pay_inner (L D : List Point) (X : Int) (d R : Nat)
    (q : Nat → Nat) (h₀ : q 0=0) (hd : q d=0)
    (h : ∀ k, 0<k → k<d → fee d R k+q k≤bill (fund L D R) (X+k)+q (k+1)) :
    wing d R≤(inner L X (X+d)).length+(7+R*9)*(right D X).length := by
  by_cases hd' : d=0
  · simp [hd',wing]
  rw [←fund_size]
  let A := fund (inner L X (X+d)) (right D X) R
  have hh : total d R≤((X,0)::A).length := by
    apply tally _ X d R q hd
    intro k hk
    by_cases hz : k=0
    · have h₁ : 1≤bill ((X,0)::A) X := by simp [bill]
      simp only [hz,Int.natCast_zero,Int.add_zero,fee,ite_true,h₀]
      omega
    · have he : bill ((X,0)::A) (X+k)=bill A (X+k) := by
        simp [bill,show X≠X+(k:Int) by omega]
      rw [he,show bill A (X+k)=bill (fund L D R) (X+k) from cash _ _ _ (by omega) (by omega)]
      exact h k (by omega) hk
  rw [List.length_cons,total,Nat.min_eq_left (by omega : 1≤d)] at hh
  unfold wing
  change _≤A.length
  omega

end LangtonsAnt.Basin.Wing
