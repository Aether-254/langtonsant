import AtollMap

/-! # Soundness of the sparse cyclic scan for arbitrary winding -/
namespace LangtonsAnt.OddTransit.Atoll
open TwoCellDiagonal Light Current Pelagic Wall
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

def budget (e f : Nat) : Letter := ⟨1,1,e,1,1,f⟩

private theorem by_field {x y : Letter}
    (ha : x.a=y.a) (hb : x.b=y.b) (he : x.e=y.e)
    (hc : x.c=y.c) (hd : x.d=y.d) (hf : x.f=y.f) : x=y := by
  cases x
  cases y
  simp_all

private theorem spare_count (q : Roster P r t) (s : Bool) (b : Int)
    (hk : 2 ≤ (wordDrift P r).1) :
    ((List.range (wordDrift P r).1.toNat).map fun i =>
        amount (spares q s) (index (wordDrift P r).1 b i)).sum=(q.extra s).length := by
  rw [Atoll.tally (by omega),spares,List.length_map]
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact Int.emod_emod _ _

theorem inventory (L : Roster P r t) (H : Roster P r (t+2))
    (hk : 2 ≤ (wordDrift P r).1) (b : Int) :
    Letter.total ((List.range (wordDrift P r).1.toNat).map (column L H b)) =
      budget (L.extra true).length (H.extra false).length := by
  have hp : 0 < (wordDrift P r).1 := by omega
  apply by_field
  · rw [project Letter.a rfl (by intros;rfl),List.map_map]
    exact once (x:=pos L true) (b:=b) hp (Int.emod_emod _ _)
  · rw [project Letter.b rfl (by intros;rfl),List.map_map]
    exact once (x:=pos L false) (b:=b) hp (Int.emod_emod _ _)
  · rw [project Letter.e rfl (by intros;rfl),List.map_map]
    exact spare_count L true b hk
  · rw [project Letter.c rfl (by intros;rfl),List.map_map]
    exact once (x:=pos H true) (b:=b+1) hp (Int.emod_emod _ _)
  · rw [project Letter.d rfl (by intros;rfl),List.map_map]
    exact once (x:=pos H false) (b:=b+1) hp (Int.emod_emod _ _)
  · rw [project Letter.f rfl (by intros;rfl),List.map_map]
    exact spare_count H false (b+1) hk

theorem possible (L : Roster P r t) (H : Roster P r (t+2))
    (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1) :
    (mode L H).safe (budget (L.extra true).length (H.extra false).length) ≠ true := by
  let b := pos L true
  let k := (wordDrift P r).1
  refine closes (n:=k.toNat) (by unfold k;omega) (column L H b) (adjacent L H h hz b)
    ?_ ?_ (inventory L H hk b)
  · have hi (a : Int) : index k a k.toNat=index k a 0 := by
      have hp : 0≤k := by unfold k;omega
      simp [index,Int.toNat_of_nonneg hp]
    simp only [column]
    rw [hi b,hi (b+1)]
  · change mark b (index k b 0)=1
    have he : b%k=b := Int.emod_emod _ _
    simp [mark,index,he]

def pair (m : Nat) : List (Bool × Bool) :=
  if m=0 then [(false,false)]
  else if m=1 then [(false,true),(true,false)]
  else [(true,true)]

def check (e m : Nat) (z : Bool) (f n : Nat) (w : Bool) :=
  (pair m).all fun p => (pair n).all fun q =>
    Flags.safe ⟨p.1,p.2,q.1,q.2,z,w⟩ (budget e f)

theorem passes (L : Roster P r t) (H : Roster P r (t+2))
    (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1) :
    check (L.extra true).length (L.matched true) L.align
      (H.extra false).length (H.matched false) H.align ≠ true := by
  have hl : (beta r L.wu,beta r L.wd) ∈ pair (L.matched true) := by
    unfold Roster.matched
    cases beta r L.wu <;> cases beta r L.wd <;> decide
  have hh : (!(beta r H.wu),!(beta r H.wd)) ∈ pair (H.matched false) := by
    unfold Roster.matched
    cases beta r H.wu <;> cases beta r H.wd <;> decide
  intro he
  exact possible L H h hz hk (List.all_eq_true.mp (List.all_eq_true.mp he _ hl) _ hh)

end LangtonsAnt.OddTransit.Atoll
