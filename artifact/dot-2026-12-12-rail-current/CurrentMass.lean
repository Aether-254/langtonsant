import CurrentPair

/-!
# Cumulative one-way traffic below a layer

Mass counts north and east steps departing below t. Spin counts
east minus north among the same steps; the checkerboard parity
forces the horizontal choice at every even layer.
-/
namespace LangtonsAnt.OddTransit.Current
open TwoCellDiagonal Light
variable {P : Nat} {r : Nat → Bool} {t : Int}

def lower (P : Nat) (r : Nat → Bool) (t : Int) :=
  ((List.range P).filter (beta r)).filter (fun i => decide (atRow r i < t))

def mass (P : Nat) (r : Nat → Bool) (t : Int) := (lower P r t).length

def spin (P : Nat) (r : Nat → Bool) (t : Int) :=
  weight (fun i => shift (atRow r i)) (lower P r t)

theorem lower_mem (i : Nat) :
    i ∈ lower P r t ↔ i<P ∧ beta r i=true ∧ atRow r i<t := by
  simp [lower];exact fun _ => and_comm

theorem upper_mem (i : Nat) :
    i ∈ port P r t (beta r) true ↔ i<P ∧ beta r i=true ∧ atRow r i=t := by
  simp [port,mem_layerPhases,atRow,and_comm,and_left_comm]

theorem lower_step (P : Nat) (r : Nat → Bool) (t : Int) :
    (lower P r (t+1)).Perm (lower P r t ++ port P r t (beta r) true) := by
  have hn : (lower P r t ++ port P r t (beta r) true).Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_range.filter _).filter _,
      (List.nodup_range.filter _).filter _,?_⟩
    rintro i hi _ hj rfl
    exact (Int.ne_of_lt ((lower_mem _).mp hi).2.2) ((upper_mem _).mp hj).2.2
  have hm : (lower P r (t+1)).Nodup := (List.nodup_range.filter _).filter _
  apply (List.perm_ext_iff_of_nodup hm hn).mpr
  intro i
  rw [List.mem_append,lower_mem,lower_mem,upper_mem]
  grind

theorem mass_step (P : Nat) (r : Nat → Bool) (t : Int) :
    mass P r (t+1) = mass P r t + up P r t := by
  have := (lower_step P r t).length_eq
  rw [List.length_append] at this
  exact this

private theorem uniform {w : Nat → Int} {xs : List Nat} {a : Int}
    (hw : ∀ i ∈ xs, w i=a) : weight w xs = (xs.length:Int)*a := by
  induction xs with
  | nil => simp [weight]
  | cons i xs ih =>
    have hm := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
    simp only [weight,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul] at hm ⊢
    rw [hw i List.mem_cons_self]
    omega

theorem spin_step (P : Nat) (r : Nat → Bool) (t : Int) :
    spin P r (t+1) = spin P r t + (up P r t:Int)*shift t := by
  unfold spin
  rw [weight_perm (lower_step P r t)]
  have hs : weight (fun i => shift (atRow r i)) (port P r t (beta r) true) =
      (up P r t:Int)*shift t :=
    uniform (by intro i hi;rw [((upper_mem _).mp hi).2.2])
  simp only [weight,List.map_append,List.sum_append] at hs ⊢
  rw [hs]

theorem empty_below (P : Nat) (r : Nat → Bool) :
    lower P r (botLayer P r) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨hi,_,he⟩ := (lower_mem _).mp hi
  exact Int.not_lt_of_ge (botLayer_le_layer hi) he

theorem no_below (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0) (w : Nat → Int) :
    net P r (botLayer P r) w=0 := by
  have hz₀ : port P r (botLayer P r) (beta r) false = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hi,hb⟩ := List.mem_filter.mp hi
    obtain ⟨hi,he⟩ := mem_layerPhases.mp hi
    have hh := botLayer_le_layer (w:=r) (nextPhase_lt (i:=i) h.period_pos)
    rw [layer_wordPos_nextPhase_of_layer_zero hz hi,he] at hh
    cases ho : outDir r i <;> simp [beta,ho,layerDelta] at hb hh <;> omega
  have hz₁ : port P r (botLayer P r) (alpha r) false = [] := by
    apply List.length_eq_zero_iff.mp
    exact (Spark.balance h hz _ false).trans (congrArg List.length hz₀)
  rw [dual,hz₀,hz₁,Int.sub_self]

theorem north_east (P : Nat) (r : Nat → Bool) :
    2*(((List.range P).filter (beta r)).length:Int) = (P:Int) + atRow r P := by
  induction P with
  | zero => rfl
  | succ n ih =>
    unfold atRow at ih ⊢
    rw [List.range_succ,List.filter_append,List.length_append,layer_wordPos_succ]
    cases hd : outDir r n <;> simp [beta,hd,layerDelta] at ih ⊢ <;> omega

theorem mass_bound (hz : layer (wordDrift P r)=0) (t : Int) :
    2*mass P r t ≤ P := by
  have hp := north_east P r
  rw [show atRow r P=0 from hz] at hp
  have hs : mass P r t ≤ ((List.range P).filter (beta r)).length := List.length_filter_le _ _
  omega

end LangtonsAnt.OddTransit.Current
