import SparkBalance

/-!
# Transport of one-way moments between neighboring diagonal layers

The phase permutation includes the wrap from P−1 to 0. Any integer
weight with a constant step modulo d on an oriented cut therefore
gives a moment balance on that cut. A zero modulus records exact
equality rather than a congruence.
-/
namespace LangtonsAnt.OddTransit.Current
open TwoCellDiagonal Light
variable {P : Nat} {r : Nat → Bool} {t : Int}

/-- The neighboring layer across one cut, not the next odd layer. -/
def edge (t : Int) (s : Bool) := if s then t+1 else t-1

def port (P : Nat) (r : Nat → Bool) (t : Int) (f : Nat → Bool) (s : Bool) :=
  (layerPhases P r t).filter (fun i => f i == s)

def weight (w : Nat → Int) (xs : List Nat) := (xs.map w).sum

theorem weight_perm {xs ys : List Nat} (hp : xs.Perm ys) (w : Nat → Int) :
    weight w xs = weight w ys := by
  unfold weight
  induction hp <;> simp_all [List.sum_cons] <;> omega

theorem cycle (P : Nat) : ((List.range P).map (nextPhase P)).Perm (List.range P) := by
  have hn : ((List.range P).map (nextPhase P)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.nodup_range.imp_of_mem
    intro i j hi hj hn he
    have h := congrArg (prevPhase P) he
    rw [prevPhase_nextPhase (List.mem_range.mp hi),
      prevPhase_nextPhase (List.mem_range.mp hj)] at h
    exact hn h
  apply (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr
  intro i
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact nextPhase_lt (Nat.zero_lt_of_lt hj)
  · intro hi
    exact ⟨_,prevPhase_lt hi,nextPhase_prevPhase hi⟩

theorem cut (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (t : Int) (s : Bool) :
    ((port P r t (beta r) s).map (nextPhase P)).Perm
      (port P r (edge t s) (alpha r) (!s)) := by
  let f := fun i => (alpha r i == !s) && decide (layer (wordPos r i)=edge t s)
  have hp := (cycle P).filter f
  rw [List.filter_map] at hp
  unfold port layerPhases
  rw [List.filter_filter,List.filter_filter]
  suffices eq : ((List.range P).filter (f ∘ nextPhase P)) =
      ((List.range P).filter fun i => (beta r i == s) && decide (layer (wordPos r i)=t)) by
    rw [← eq];exact hp
  apply List.filter_congr
  intro i hi
  have hn := List.mem_range.mp hi
  simp only [Function.comp_apply,f,layer_wordPos_nextPhase_of_layer_zero hz hn,alpha,
    inDir_nextPhase h.1 hn,beta]
  cases s <;> cases outDir r i <;> simp [edge,layerDelta] <;> omega

theorem cut_count (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (t : Int) (s : Bool) :
    Spark.traffic P r (edge t s) (beta r) (!s) = Spark.traffic P r t (beta r) s := by
  rw [← Spark.balance h hz]
  have hp := (cut h hz t s).length_eq
  rw [List.length_map] at hp
  exact hp.symm

private theorem accumulate {d a : Int} {w : Nat → Int} {xs : List Nat}
    (hw : ∀ i ∈ xs, d ∣ w (nextPhase P i) - w i - a) :
    d ∣ weight w (xs.map (nextPhase P)) - weight w xs - (xs.length:Int)*a := by
  induction xs with
  | nil => simp [weight]
  | cons i xs ih =>
    have hg := Int.dvd_add (hw _ List.mem_cons_self)
      (ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)))
    simp only [weight,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul] at hg ⊢
    rw [show (w (nextPhase P i) + ((xs.map (nextPhase P)).map w).sum) -
        (w i + (xs.map w).sum) - ((xs.length:Int)*a+a) = (w (nextPhase P i)-w i-a) +
      (((xs.map (nextPhase P)).map w).sum - (xs.map w).sum - (xs.length:Int)*a) by omega]
    exact hg

theorem transport (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    {s : Bool} {d a : Int} {w : Nat → Int}
    (hw : ∀ i ∈ port P r t (beta r) s, d ∣ w (nextPhase P i) - w i - a) :
    d ∣ weight w (port P r (edge t s) (alpha r) (!s)) -
      weight w (port P r t (beta r) s) - (Spark.traffic P r t (beta r) s:Int)*a := by
  rw [← weight_perm (cut h hz t s)]
  exact accumulate hw

end LangtonsAnt.OddTransit.Current
