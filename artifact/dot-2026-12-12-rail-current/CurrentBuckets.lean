import CurrentClock

/-!
# The two wall buckets

Use the full, uncompressed prefix counts. At the lower wall the
two buckets count north and east departures; at the upper wall,
south and west. A one-pair seam knows its transit alignment from
their signed difference, with no use of the phase times.
-/
namespace LangtonsAnt.OddTransit.Current
open TwoCellDiagonal Light RankPorts Word104
variable {P : Nat} {r : Nat → Bool} {t : Int} {d : Nat}

def bucket (P : Nat) (r : Nat → Bool) (d : Nat) (p : Bool) :=
  (List.range P).countP fun i => decide (atRow r i - botLayer P r < d) &&
    decide (outDir r i = towards false p)

private def points (r : Nat → Bool) (p : Bool) (i : Nat) :=
  decide (outDir r i=towards false p)

theorem bucket_eq (P : Nat) (r : Nat → Bool) (d : Nat) (p : Bool) :
    bucket P r d p = (lower P r (botLayer P r+d)).countP (points r p) := by
  rw [bucket,lower,List.countP_filter,List.countP_filter]
  apply List.countP_congr
  intro i _
  have he : atRow r i - botLayer P r < d ↔ atRow r i < botLayer P r+d := by omega
  cases p <;> cases h : outDir r i <;> simp [points,towards,beta,h,he]

private theorem two_counts (xs : List Nat) (hs : ∀ i ∈ xs, beta r i=true) :
    xs.length = xs.countP (points r false) + xs.countP (points r true) ∧
    weight (fun i => shift (atRow r i)) xs =
      (xs.countP (points r true):Int) - xs.countP (points r false) := by
  induction xs with
  | nil => simp [weight]
  | cons i xs ih =>
    have ⟨ha,hb⟩ := ih (fun j hj => hs _ (List.mem_cons_of_mem _ hj))
    have hi := hs _ List.mem_cons_self
    have hh := inDir_horizontal_eq r i
    change (inDir r i).horizontal = decide (atRow r i % 2 = 1) at hh
    simp only [List.length_cons,List.countP_cons,weight,List.map_cons,List.sum_cons] at hb ⊢
    unfold shift at hb
    cases hd : inDir r i <;> cases hc : r i <;>
      simp [points,towards,hc,hd,beta,outDir,turn,Direction.left,Direction.right,
        Direction.horizontal,shift] at hh hi ⊢ <;> split <;> omega

theorem lower_buckets (P : Nat) (r : Nat → Bool) (d : Nat) :
    mass P r (botLayer P r+d) = bucket P r d false + bucket P r d true ∧
    spin P r (botLayer P r+d) = (bucket P r d true:Int) - bucket P r d false := by
  rw [bucket_eq,bucket_eq]
  exact two_counts _ (fun i hi => ((lower_mem i).mp hi).2.1)

theorem aligned (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (q : Ray.Roster P r t) :
    q.align=true ↔ (wordDrift P r).1 ∣ 1 - spin P r t := by
  rw [Ray.Roster.align,decide_eq_true_eq,← Spark.offset_iff]
  obtain ⟨z,_,hx⟩ := paired_quotient h hz (roster_pair q)
  unfold x at hx
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a+z,by rw [Int.mul_add];omega⟩
  · rintro ⟨a,ha⟩
    exact ⟨a-z,by rw [Int.mul_sub];omega⟩

theorem align_three (h : ConsistentWord P r) (hd : wordDrift P r=(3,-3))
    (q : Ray.Roster P r t) : q.align=true ↔ spin P r t % 3=1 := by
  rw [aligned h (by rw [hd];rfl),hd]
  change (3:Int) ∣ 1 - spin P r t ↔ _
  omega

theorem align_two (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (q : Ray.Roster P r t) : q.align=true ↔ mass P r t % 2=1 := by
  have hl : botLayer P r ≤ t := by
    obtain ⟨hi,he⟩ := mem_layerPhases.mp q.up_mem
    rw [← he];exact botLayer_le_layer hi
  obtain ⟨d,he⟩ : ∃ d : Nat, t=botLayer P r+d := ⟨(t-botLayer P r).toNat,by omega⟩
  rw [aligned h (by rw [hd];rfl),hd,he]
  change (2:Int) ∣ 1 - spin P r (botLayer P r+d) ↔ _
  obtain ⟨h₁,h₂⟩ := lower_buckets P r d
  omega

end LangtonsAnt.OddTransit.Current
