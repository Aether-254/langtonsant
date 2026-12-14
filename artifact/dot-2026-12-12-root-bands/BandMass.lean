import BandLimit

/-!
# Summing layer estimates without a factor of the patch size

At depth h there are at most m−4h actual sites in the remaining core.
For each unused slot, include a dummy payment at the current ticket.
The ticket can only increase toward the next core, so at most four
tickets have to be charged when crossing a layer, even in a tie.
-/

namespace LangtonsAnt.RangePower.Root.Cone.Bands
open Patch (Guard)
open Mouth (tally tally_le tally_mono)
noncomputable section
open scoped Classical

def load (A : List Point) (s : State) (n K h : Nat) :=
  tally (core A h) s n + (width A.length h-size A h)*ticket A.length K h

def reserve (m K h : Nat) := 16*((width m h+8)*cap K h)

variable {A : List Point} {s : State} {h n K m B : Nat} {P : Point → Prop}

private theorem points (hp : ∀ p∈A, visits s n p ≤ B) :
    tally (fun p => p∈A) s n ≤ A.length * B := by
  induction A with
  | nil =>
    rw [Mouth.tally_empty (f:=fun p => p ∈ ([] : List Point)) (by simp) _ _]
    exact Nat.zero_le _
  | cons z xs ih =>
    have hh := ih (fun p hm => hp p (List.mem_cons_of_mem _ hm))
    have ht := tally_le (f:=fun p => p∈z::xs) (g:=fun p => p=z) (h:=fun p => p∈xs)
      (fun _ he => List.mem_cons.mp he) s n
    have hz := hp z (by simp)
    rw [visits,Mouth.visits_eq] at hz
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem tally_count (hc : ∀ p, P p → p∈A) (hp : ∀ p, P p → visits s n p ≤ B) :
    tally P s n ≤ count A P * B := by
  let L := A.filter (fun z => decide (P z))
  have ht : tally P s n ≤ tally (fun p => p∈L) s n :=
    tally_mono (fun p he => List.mem_filter.mpr ⟨hc _ he,decide_eq_true he⟩) s n
  apply Nat.le_trans ht
  exact points (A:=L) (fun p hm => hp _ (of_decide_eq_true (List.mem_filter.mp hm).2))

theorem flat (g : Guard s n A K) (h : Nat) :
    load A s n K h ≤ width A.length h * threshold A.length K := by
  have ht := tally_count (P:=core A h) (A:=A) (fun _ he => he.1)
    (fun _ he => bound g he.1)
  have hn : size A h ≤ width A.length h := capacity A h
  have hu := Nat.mul_le_mul_left (width A.length h-size A h) (ticket_upper A.length K h)
  rw [Nat.sub_mul _ _ (threshold A.length K)] at hu
  have hh := Nat.mul_le_mul_right (threshold A.length K) hn
  unfold load
  unfold size at *
  omega

theorem four (g : Guard s n A K) (hw : 8 ≤ width A.length h) :
    load A s n K h ≤ load A s n K (h+1) + 4*ticket A.length K h := by
  have hx := tally_le (f:=core A h) (g:=layer A h) (h:=core A (h+1))
    (fun p hp => by
      by_cases he : core A (h+1) p
      · exact Or.inr he
      · exact Or.inl ⟨hp,he⟩) s n
  have hy := tally_count (P:=layer A h) (A:=A) (fun _ he => he.1.1)
    (fun _ he => local_cap g (by omega) he)
  have hh : count A (layer A h) + (width A.length h - size A h) ≤
      4 + (width A.length (h+1) - size A (h+1)) := by
    have ha := capacity A h
    have hb := capacity A (h+1)
    have ht := partition A h
    unfold width at *
    omega
  have ht := Nat.mul_le_mul_right (ticket A.length K h) hh
  rw [Nat.add_mul,Nat.add_mul] at ht
  have hu := Nat.mul_le_mul_left (width A.length (h+1) - size A (h+1)) (advance hw K)
  unfold load
  omega

theorem rolling (hw : 8 ≤ width m h) (K : Nat) :
    4*ticket m K h + reserve m K h ≤ reserve m K (h+1) + 4 := by
  have he : width m h = width m (h+1) + 4 := by unfold width at *;omega
  unfold ticket reserve
  rw [he,cap_double, ←Nat.mul_assoc (width m (h+1)+8)]
  simp only [Nat.add_mul]
  omega

theorem load_zero (A : List Point) (s : State) (n K : Nat) :
    load A s n K 0 = tally (fun p => p∈A) s n := by
  simp [load,size_zero,width,exhaust]

end
end LangtonsAnt.RangePower.Root.Cone.Bands
