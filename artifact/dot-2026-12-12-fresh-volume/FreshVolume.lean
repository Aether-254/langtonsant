import InkHull
import PortalGrowth

/-!
# Discovery counts along a translating ant

No support restriction. Count first visits, optionally retaining
only the cells selected by a predicate. This section gives a
duplicate-free finite list for a time interval starting at zero.
-/
namespace LangtonsAnt.Oblique.Clock.Survey
open Ink Growth Chord Chord.Tripod

def fresh (s : State) (i : Nat) :=
  (List.range i).all fun j => decide ((run s j).pos≠(run s i).pos)

def arrivals (s : State) (a : Point → Bool) (n : Nat) :=
  ((List.range n).filter fun i => fresh s i && a (run s i).pos).map fun i => (run s i).pos

def reach (s : State) (n : Nat) := (arrivals s (fun _ => true) n).length

def inside (s : State) (R : Nat) (p : Point) :=
  decide (mag (p.1-s.pos.1)≤R ∧ mag (p.2-s.pos.2)≤R)

def tally (s : State) (R n : Nat) := (arrivals s (inside s R) n).length

def gain (s : State) (N P : Nat) := reach s (N+P)-reach s N

variable {s : State} {a : Point → Bool} {p : Point} {i n k R P : Nat}

theorem fresh_iff : fresh s i=true ↔ First s i := by
  simp only [fresh,List.all_eq_true,List.mem_range,decide_eq_true_eq,First]

theorem inside_iff : inside s R p=true ↔ Near s.pos p R := by
  simp only [inside,decide_eq_true_eq,Near]

theorem arrivals_iff : p∈arrivals s a n ↔ Seen s n p ∧ a p=true := by
  simp only [arrivals,List.mem_map,List.mem_filter,List.mem_range,Bool.and_eq_true,fresh_iff]
  constructor
  · rintro ⟨i,⟨hi,_,ha⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,ha⟩
  · rintro ⟨⟨i,hi,he⟩,ha⟩
    obtain ⟨j,hj,hf⟩ := exists_first_nat (fun j => (run s j).pos=p) ⟨i,he⟩
    have ht : j≤i := Nat.le_of_not_lt (fun h => hf i h he)
    refine ⟨j,⟨by omega,?_,hj.symm ▸ ha⟩,hj⟩
    intro l hl h
    exact hf l hl (h.trans hj)

theorem unique (s : State) (a : Point → Bool) (n : Nat) :
    (arrivals s a n).Nodup := by
  unfold arrivals List.Nodup
  apply List.pairwise_map.mpr
  apply (List.pairwise_lt_range.filter _).imp_of_mem
  intro i j _ hj hij
  have ht := (List.mem_filter.mp hj).2
  rw [Bool.and_eq_true] at ht
  exact (fresh_iff.mp ht.1) i hij

theorem advance (s : State) (a : Point → Bool) (n : Nat) :
    (arrivals s a (n+1)).length=(arrivals s a n).length+
      if fresh s n && a (run s n).pos then 1 else 0 := by
  unfold arrivals
  rw [List.range_succ,List.filter_append,List.map_append,List.length_append]
  cases h : fresh s n && a (run s n).pos <;> simp [List.filter,h]

theorem gap (s : State) (n k : Nat) : reach s n≤reach s (n+k) ∧
    reach s (n+k)≤reach s n+k := by
  unfold reach
  induction k with
  | zero => simp
  | succ k ih => rw [←Nat.add_assoc,advance];split <;> omega

theorem price (s : State) (n P : Nat) : gain s n P≤P := by
  unfold gain
  have := gap s n P
  omega

theorem full (ha : ∀ i, i<n → a (run s i).pos=true) :
    (arrivals s a n).length=reach s n := by
  unfold reach
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance,advance,ha n (by omega),ih (fun i hi => ha i (by omega))]

#print axioms arrivals_iff
#print axioms unique
#print axioms advance
#print axioms price
#print axioms full
end LangtonsAnt.Oblique.Clock.Survey

/-!
# Translation and the discovery clock

After a gated number of periods, moving by one period preserves
first visits. The count therefore increases by a fixed amount on
every period, both without truncation and with the square expanded
by the dominant drift coordinate.
-/
namespace LangtonsAnt.Oblique.Clock.Survey
open Ink Growth Chord Chord.Tripod

variable {s : State} {v : Point} {T P K B R i n N : Nat} {a b : Point → Bool}

theorem first_shift (hp : 0<P) (h : HighwayFrom s T P v) (hb : Base s T P B)
    (g : Gate v B K) (hi : T+P*K≤i) : First s (i+P) ↔ First s i := by
  have add (j : Nat) (hj : T≤j) : (run s (j+P)).pos=addPoint (run s j).pos v := (h j hj).1
  constructor
  · intro hx j hj he
    have h₀ : T≤j := by
      apply Nat.le_of_not_lt
      intro ht
      exact outside hp h hb g hi (he ▸ hb j (by omega))
    apply hx (j+P) (by omega)
    rw [add j h₀,add i (by omega),he]
  · intro hx j hj he
    have h₀ : T+P≤j := by
      apply Nat.le_of_not_lt
      intro ht
      exact outside hp h hb g (by omega : T+P*K≤i+P) (he ▸ hb j ht)
    obtain ⟨l,rfl⟩ := Nat.le.dest (by omega : P≤j)
    rw [Nat.add_comm P l,add l (by omega),add i (by omega)] at he
    simp only [addPoint,Prod.mk.injEq] at he
    exact hx l (by omega) (Prod.ext (by omega) (by omega))

private theorem transit
    (hs : ∀ i, N≤i → (First s (i+P) ↔ First s i))
    (hm : ∀ i, N≤i → b (run s (i+P)).pos=a (run s i).pos)
    (ha : ∀ i, i<N → a (run s i).pos=true)
    (hb : ∀ i, i<N+P → b (run s i).pos=true) (hn : N≤n) :
    (arrivals s b (n+P)).length=(arrivals s a n).length+gain s N P := by
  obtain ⟨k,rfl⟩ := Nat.le.dest hn
  induction k with
  | zero =>
    rw [Nat.add_zero,full hb,full ha,gain,Nat.add_sub_of_le (gap s N P).1]
  | succ k ih =>
    have hi : N≤N+k := by omega
    have he : fresh s (N+k+P)=fresh s (N+k) := by
      apply Bool.eq_iff_iff.mpr
      rw [fresh_iff,fresh_iff,hs _ hi]
    rw [show N+(k+1)+P=N+k+P+1 by omega,←Nat.add_assoc N k 1,advance,advance,
      he,hm _ hi,ih hi]
    omega

theorem temporal (hp : 0<P) (h : HighwayFrom s T P v) (hb : Base s T P B)
    (g : Gate v B K) (hn : T+P*K≤n) :
    reach s (n+P)=reach s n+gain s (T+P*K) P := by
  exact transit (a:=fun _ => true) (b:=fun _ => true)
    (fun _ => first_shift hp h hb g) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) hn

theorem temporal_blocks (hp : 0<P) (h : HighwayFrom s T P v) (hb : Base s T P B)
    (g : Gate v B K) (hn : T+P*K≤n) (k : Nat) :
    reach s (n+P*k)=reach s n+gain s (T+P*K) P*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,temporal hp h hb g (by omega),ih,
      Nat.mul_succ,Nat.add_assoc]

theorem initial (hp : 0<P) (h : HighwayFrom s T P v) (hb : Base s T P B)
    (hr : B+K*speed v≤R) (hi : i<T+P*K+P) :
    Near s.pos (run s i).pos R := by
  by_cases hs : i<T
  · have := hb i (by omega)
    unfold Near at *
    omega
  let j := T+(i-T)%P
  let k := (i-T)/P
  have hj : j<T+P := by unfold j;have := Nat.mod_lt (i-T) hp;omega
  have hk : k≤K := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.succ_mul,Nat.mul_comm K];omega
  have he : j+P*k=i := by
    unfold j k
    rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le (by omega)]
  have hw := (repeat_shift h k j (by unfold j;omega)).1
  rw [he] at hw
  have hx : ((k:Int)*v.1).natAbs≤K*speed v := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul hk (Nat.le_max_left _ _)
  have hy : ((k:Int)*v.2).natAbs≤K*speed v := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul hk (Nat.le_max_right _ _)
  have hu := hb j hj
  rw [hw]
  simp only [Near,mag,times] at hu ⊢
  omega

theorem spatial (hp : 0<P) (h : HighwayFrom s T P v) (hb : Base s T P B)
    (g : Gate v B K) (hr : B+K*speed v≤R) (hn : T+P*K≤n) :
    tally s (R+speed v) (n+P)=tally s R n+gain s (T+P*K) P := by
  refine transit (a:=inside s R) (b:=inside s (R+speed v))
    (fun _ => first_shift hp h hb g) ?_ ?_ ?_ hn
  · intro i hi
    apply Bool.eq_iff_iff.mpr
    rw [inside_iff,inside_iff,near_shift hp h hb g (by omega) hi]
  · intro i hi
    exact inside_iff.mpr (initial hp h hb hr (by omega))
  · intro i hi
    exact inside_iff.mpr (initial hp h hb (by omega : B+K*speed v≤R+speed v) hi)

#print axioms first_shift
#print axioms temporal
#print axioms temporal_blocks
#print axioms initial
#print axioms spatial
end LangtonsAnt.Oblique.Clock.Survey
