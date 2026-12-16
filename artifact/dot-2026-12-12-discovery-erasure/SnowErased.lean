import SnowSigned
import SnowStream

/-!
# Returning to a genuine Langton path

For genuine orbits the initial positive defect vanishes. To
obtain a two-sided statement, reflect the path and complement
the read bits; the reflected path also has no defects. We only
require this at the start, not after any of the erasures.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding

theorem flip_injective {p q : Point} (h : flipP p=flipP q) : p=q := by
  have hh := congrArg flipP h
  simpa only [flipP,Int.neg_neg] using hh

namespace Path
variable {c s : Path} {m N : Nat}

def Clean (s : Path) := ∀ i j, i<j → s.p j=s.p i →
  (∀ k, i<k → k<j → s.p k≠s.p i) → s.b j≠s.b i

theorem Clean.zero (h : s.Clean) (N : Nat) : s.faults N=0 := by
  have hf (i : Nat) : s.fee N i=0 := by
    rw [fee,ite_eq_right]
    rintro ⟨hb,t,ht,_,he,hb',hh⟩
    exact h i t ht he hh (hb'.trans hb.symm)
  unfold faults
  simp only [show s.fee N=(fun _ => 0) from funext hf]
  clear hf
  induction N with
  | zero => rfl
  | succ N ih => rw [total,ih,Int.add_zero]

theorem Clean.reflect (h : s.Clean) : s.reflected.Clean := by
  intro i j hij he hp
  have hb := h i j hij (flip_injective he)
    (fun k hk hk' e => hp k hk hk' (congrArg flipP e))
  change (!s.b j)≠(!s.b i)
  cases hi : s.b i <;> cases hj : s.b j <;> simp [hi,hj] at hb ⊢

theorem spent_flip (s : Path) (N : Nat) : s.reflected.spent N=s.spent N := by
  apply total_same
  intro k _
  have ho : s.reflected.Old k ↔ s.Old k := by
    constructor
    · rintro ⟨j,hj,he⟩
      exact ⟨j,hj,flip_injective he⟩
    · rintro ⟨j,hj,he⟩
      exact ⟨j,hj,congrArg flipP he⟩
  by_cases hs : s.Old k
  · rw [back,ite_eq_left (ho.mpr hs),back,ite_eq_left hs]
  rw [back,ite_eq_right (fun h => hs (ho.mp h)),back,ite_eq_right hs]

theorem Supported.unflip (h : Supported c m s.reflected N) : Supported c.reflected m s N := by
  intro k hk
  obtain ⟨i,hi,he⟩ := h k hk
  have hh := congrArg flipP he
  refine ⟨i,hi,?_⟩
  simpa only [reflected,flipP,Int.neg_neg] using hh

theorem Clean.erase (h : s.Clean) (N : Nat) :
    ∃ c : Path, ∃ m, c.Simple m ∧ Supported c m s N ∧
      ((s.turns N).natAbs:Int)≤((c.turns m).natAbs:Int)+4*s.spent N := by
  by_cases ht : 0≤s.turns N
  · obtain ⟨c,m,hc,hp,he⟩ := s.signed N
    rw [h.zero N] at he
    exact ⟨c,m,hc,hp,by omega⟩
  obtain ⟨c,m,hc,hp,he⟩ := s.reflected.signed N
  rw [h.reflect.zero N,s.spent_flip,s.opposite] at he
  refine ⟨c.reflected,m,c.reflect_simple hc,hp.unflip,?_⟩
  rw [c.opposite]
  omega

#print axioms Clean.zero
#print axioms Clean.reflect
#print axioms Clean.erase
end Path

namespace Erased
open Survey

theorem clean (s : State) : (orbit s).Clean := by
  intro i j hij he hp
  change (run s j).pos=(run s i).pos at he
  have ha : ∀ k, k<j-(i+1) → (run (run s (i+1)) k).pos≠(run s i).pos := by
    intro k hk
    rw [←run_add]
    exact hp _ (by omega) (by omega)
  have hh := board_unchanged_of_avoids (run s (i+1)) (run s i).pos (j-(i+1)) ha
  rw [←run_add,Nat.add_sub_of_le hij] at hh
  have hm : readColor s j=(!readColor s i) := by
    change (run s j).board (run s j).pos=_
    rw [he,hh]
    exact flip_same _ _
  change readColor s j≠readColor s i
  rw [hm]
  cases readColor s i <;> decide

theorem repeat_count (s : State) (N : Nat) :
    (orbit s).spent N=(N:Int)-(reach s N:Int) := by
  unfold Path.spent
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [total,ih]
    cases he : Survey.fresh s N with
    | false =>
      have hr := (Stream.exempt he).1
      have ho : (orbit s).Old N := by
        apply Classical.byContradiction
        intro hh
        have hf : Survey.fresh s N=true := by
          apply fresh_iff.mpr
          exact fun i hi hb => hh ⟨i,hi,hb⟩
        rw [he] at hf
        contradiction
      rw [Path.back,ite_eq_left ho,hr]
      omega
    | true =>
      have hr := (Stream.paid he).1
      have ho : ¬(orbit s).Old N := by
        rintro ⟨i,hi,hb⟩
        exact fresh_iff.mp he i hi hb
      rw [Path.back,ite_eq_right ho,hr]
      omega

theorem sublength {s : State} {N m : Nat} {c : Path}
    (h : c.Simple m) (hp : c.Supported m (orbit s) N) : m≤reach s N := by
  let ps := arrivals s (fun _ => true) N
  have hc (i : Nat) (hi : i<m) (_ : (0:Int)<1) : c.p i∈ps := by
    obtain ⟨t,ht,he⟩ := hp i hi
    exact arrivals_iff.mpr ⟨⟨t,ht,he.symm⟩,rfl⟩
  have hh := pay_once (fun _ => 1) (fun _ => by decide) m c.p h ps hc
  have hl (n : Nat) : total n (fun _ => 1)=(n:Int) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [total,ih,Int.natCast_succ]
  have hr (xs : List Point) : (xs.map (fun _ => (1:Int))).sum=(xs.length:Int) := by
    induction xs with
    | nil => rfl
    | cons p xs ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Int.natCast_succ,Int.add_comm]
  rw [hl,hr] at hh
  change m≤ps.length
  omega

#print axioms clean
#print axioms repeat_count
#print axioms sublength
end Erased
end LangtonsAnt.Oblique.Clock.Snow.Winding

/-!
# Linear cost for few repeats

R=N−V counts repeat query times. Erasure costs at most 4R in
the all-read imbalance. Discarding all repeat reads loses at
most one more unit per repeat. Quadratic control is then
needed only for a single simple path with at most V queries.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Erased
open Survey

theorem remainder (s : State) (N : Nat) :
    (Stream.allTurns s N-Stream.gain s N).natAbs≤N-reach s N := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ N ih =>
    rw [Stream.roll]
    cases he : Survey.fresh s N with
    | false =>
      obtain ⟨hr,hg⟩ := Stream.exempt he
      have := size s N
      rw [hr,hg]
      cases h : readColor s N <;> simp [weight] <;> omega
    | true =>
      obtain ⟨hr,hg⟩ := Stream.paid he
      rw [hr,hg];omega

theorem residual (s : State) (N : Nat) :
    let V := reach s N
    let R := N-V
    let D := (Stream.allTurns s N).natAbs-4*R
    D*D≤4*V+24 := by
  obtain ⟨c,m,hs,hp,hb⟩ := (clean s).erase N
  rw [repeat_count] at hb
  have hl := sublength hs hp
  have hs' := Compass.absolute c hs
  have ht : (Stream.allTurns s N).natAbs-4*(N-reach s N)≤(c.turns m).natAbs := by
    unfold Stream.allTurns
    have := size s N
    omega
  exact Nat.le_trans (Nat.mul_le_mul ht ht) (by omega)

theorem read_colors (s : State) (N : Nat) :
    let V := reach s N
    let R := N-V
    let H := Stream.reads s N
    let D := (2*(H:Int)-(N:Int)).natAbs-4*R
    D*D≤4*V+24 := by
  have hh := residual s N
  dsimp only at hh
  rwa [Stream.all_count] at hh

theorem first_colors (s : State) (N : Nat) :
    let V := reach s N
    let R := N-V
    let D := (2*(white s N:Int)-(V:Int)).natAbs-5*R
    D*D≤4*V+24 := by
  have := remainder s N
  have h : (Stream.gain s N).natAbs-5*(N-reach s N)≤
      (Stream.allTurns s N).natAbs-4*(N-reach s N) := by omega
  exact Nat.le_trans (Nat.mul_le_mul h h) (residual s N)

theorem ink (s : State) (N B : Nat) (hc : reach s N≤white s N+B) :
    let V := reach s N
    let R := N-V
    let E := V-2*B-5*R-2
    E*E≤8*B+20*R+28 := by
  let V := reach s N
  let R := N-V
  let x := V-2*B-5*R
  have hd : x≤(2*(white s N:Int)-(V:Int)).natAbs-5*R := by unfold x V;omega
  have hh : x*x≤4*V+24 := Nat.le_trans (Nat.mul_le_mul hd hd) (first_colors s N)
  have ht : V≤2*B+5*R+x := by unfold x;omega
  change (x-2)*(x-2)≤8*B+20*R+28
  by_cases hx : x≤2
  · rw [show x-2=0 by omega];omega
  have he : (x-2+2)*(x-2+2)≤4*V+24 := by
    rwa [Nat.sub_add_cancel (by omega : 2≤x)]
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add] at he
  omega

theorem finite (f : FiniteState) (N : Nat) :
    let V := reach f.toState N
    let R := N-V
    let B := f.black.length
    let E := V-2*B-5*R-2
    E*E≤8*B+20*R+28 :=
  ink f.toState N f.black.length
    (charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N)

#print axioms remainder
#print axioms residual
#print axioms read_colors
#print axioms first_colors
#print axioms ink
#print axioms finite
end LangtonsAnt.Oblique.Clock.Snow.Winding.Erased
