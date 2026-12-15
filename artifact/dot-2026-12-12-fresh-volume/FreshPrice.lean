import FreshVolume

/-!
# Project the walk on its net Manhattan direction

One physical step can only increase the signed advance by one.
Every intermediate integer must therefore be represented at
a different site, regardless of the initial coloring.
-/
namespace LangtonsAnt.Oblique.Clock.Survey
open Ink Growth

def steer (v x : Int) : Int := if v<0 then -x else x

def progress (v o p : Point) :=
  (steer v.1 (p.1-o.1)+steer v.2 (p.2-o.2)).toNat

def stride (v : Point) := v.1.natAbs+v.2.natAbs

variable {s : State} {v : Point} {n i T P B K : Nat}

theorem progress_self (v p : Point) : progress v p p=0 := by
  simp [progress,steer]

theorem progress_step (v o : Point) (s : State) (i : Nat) :
    progress v o (run s (i+1)).pos≤progress v o (run s i).pos+1 := by
  have unit (p : Point) (d : Direction) : progress v o (move p d)≤progress v o p+1 := by
    cases d <;> simp only [move,progress,steer] <;> split <;> split <;> omega
  rw [run_succ]
  exact unit _ _

private theorem scaled (a : Int) (k : Nat) :
    steer a ((k:Int)*a)=(↑(k*a.natAbs):Int) := by
  by_cases h : a<0
  · rw [steer,ite_eq_left h,Int.natCast_mul,show (a.natAbs:Int) = -a by omega,Int.mul_neg]
  · rw [steer,ite_eq_right h,Int.natCast_mul,show (a.natAbs:Int) = a by omega]

theorem progress_mul (v p : Point) (k : Nat) :
    progress v p (addPoint p (times v k))=k*stride v := by
  have cancel (a b : Int) : a+b-a=b := by omega
  simp only [progress,times,addPoint,cancel,scaled,stride,Nat.mul_add]
  omega

theorem visited_length (s : State) (v : Point) (hi : i≤n) :
    progress v (run s i).pos (run s n).pos≤reach s n := by
  let d := progress v (run s i).pos
  have sub : (List.range (d (run s n).pos)) ⊆
      (arrivals s (fun _ => true) n).map d := by
    intro k hk
    have hl : k<d (run s n).pos := List.mem_range.mp hk
    obtain ⟨j,⟨hj,hj',hd⟩,hf⟩ := exists_first_nat
      (fun j => i≤j ∧ j≤n ∧ k<d (run s j).pos) ⟨n,hi,Nat.le_refl _,hl⟩
    have hu : i<j := by
      have hw : d (run s i).pos=0 := progress_self _ _
      by_cases he : i=j
      · rw [←he,hw] at hd;omega
      · omega
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    have hx : d (run s l).pos≤k :=
      Nat.le_of_not_lt (fun h => hf l (by omega) ⟨by omega,by omega,h⟩)
    have ht : d (run s l.succ).pos≤d (run s l).pos+1 := progress_step _ _ _ _
    exact List.mem_map.mpr ⟨_,arrivals_iff.mpr ⟨⟨l,by omega,rfl⟩,rfl⟩,by omega⟩
  have hc := List.nodup_range.length_le_of_subset sub
  rw [List.length_range,List.length_map] at hc
  exact hc

theorem perimeter (hp : 0<P) (h : HighwayFrom s T P v) (hb : Base s T P B) (g : Gate v B K) :
    stride v≤gain s (T+P*K) P := by
  let N := T+P*K
  let k := reach s N+1
  have hn : T≤N := by unfold N;omega
  have ht := visited_length s v (by omega : N≤N+P*k)
  have hm : (run s (N+P*k)).pos=addPoint (run s N).pos (times v k) :=
    (repeat_shift h k N hn).1
  rw [hm,progress_mul,
    temporal_blocks hp h hb g (Nat.le_refl N),Nat.mul_comm k] at ht
  apply Nat.le_of_not_lt
  intro hl
  have hh := Nat.mul_le_mul_right k (show gain s (T+P*K) P+1≤stride v from hl)
  rw [Nat.add_mul,Nat.one_mul] at hh
  unfold k at ht hh
  omega

theorem positive (hp : 0<P) (h : HighwayFrom s T P v) (hb : Base s T P B) (g : Gate v B K) :
    0<gain s (T+P*K) P := by
  have hs := speed_pos (h.drift_ne_zero hp)
  have hw := perimeter hp h hb g
  unfold speed at hs
  unfold stride at hw
  omega

#print axioms progress_step
#print axioms progress_mul
#print axioms visited_length
#print axioms perimeter
#print axioms positive
end LangtonsAnt.Oblique.Clock.Survey
