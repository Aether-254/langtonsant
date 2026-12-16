import SnowTiny

/-!
# Two marks: geometry of the only unresolved candidate

With 14 distinct sites in 16 queries we can afford only two
revisits. One has to occur at index 4. Two more in succession
are therefore impossible. The first black read after index 4
cannot come too early: restart the existing bound at its L row.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Tiny
open Survey

abbrev R := false
abbrev L := true

structure Case (s : State) : Prop where
  last : reach s 16=14
  budget : ∀ i, reach s i≤white s i+2
  fourth : Survey.fresh s 4=false
  start : Tail s 5 [R,R,R,R,L]

variable {s : State} {i k : Nat} {w : List Bool} {b' : Bool}

theorem make (f : FiniteState) (hf : f.black.length=2) (hv : reach f.toState 16=14) :
    Case f.toState := by
  have hb (i : Nat) : reach f.toState i≤white f.toState i+2 := by
    have := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) i
    omega
  have hw := hb 16
  obtain ⟨_,hr,h₄,hl,_⟩ := Square.forced (s:=f.toState) (n:=16) (by omega)
  have h := (Tail.empty f.toState).extend.extend.extend.extend.extend
  change Tail f.toState 5 [readColor f.toState 0,readColor f.toState 1,
    readColor f.toState 2,readColor f.toState 3,readColor f.toState 4] at h
  rw [hr 0 (by decide),hr 1 (by decide),hr 2 (by decide),hr 3 (by decide),hl] at h
  exact ⟨hv,hb,h₄,h⟩

private theorem still (h : Survey.fresh s i=false) : reach s (i+1)=reach s i := by
  unfold reach
  rw [advance,h]
  rfl

theorem limit (h : Case s) (hi : 5≤i) : reach s i<i := by
  have hr := (gap s 5 (i-5)).2
  rw [Nat.add_sub_of_le hi] at hr
  have h₅ : reach s 5=reach s 4 := still h.fourth
  have := size s 4
  omega

theorem pair (h : Case s) (hi : 5≤i) (hm : i≤14)
    (ha : Survey.fresh s i=false) (hb : Survey.fresh s (i+1)=false) : False := by
  have ge := (gap s (i+1+1) (16-(i+1+1))).2
  rw [Nat.add_sub_of_le (by omega : i+1+1≤16)] at ge
  have := limit h hi
  have := still ha
  have := still hb
  have := h.last
  omega

theorem next (h : Tail s i w) (hr : readColor s i=b') : Tail s (i+1) (w++[b']) := by
  have := h.extend
  rwa [hr] at this

theorem square (h : Case s) (hi : 5≤i) (hm : i≤14)
    (hw : Tail s i [L,R,R,R]) : False := by
  obtain ⟨ha,hr⟩ := hw.forced (by decide)
  have ht := next hw (show readColor s i=R from hr)
  have hu : Tail s (i+1) [R,R,R,R] := ht.keep rfl
  exact pair h hi hm ha (hu.forced (by decide)).1

theorem turn (h : Case s) (hi : 4<i) (hm : i<14)
    (hw : Tail s i [L,R,R]) : readColor s i=L := by
  cases he : readColor s i with
  | true => rfl
  | false => exact (square h (i:=i+1) (by omega) (by omega) (next hw he)).elim

theorem pale (h : white s i≤k) : white s (i+1)≤k+1 := by
  rw [white_step,tick]
  split <;> omega

theorem dark (h : white s i≤k) (he : readColor s i=L) : white s (i+1)≤k := by
  rw [white_step,tick,he]
  simp [L]
  exact h

theorem stay (h : Case s) (hi : 5≤i) (hm : i<16)
    (hw : white s i≤k) (hl : 10*k+16+i+7*(15-i)<134) : readColor s i=R := by
  apply Bool.eq_false_iff.mpr
  intro hc
  have hx : (⟨[true],16,6,4,[]⟩ : Row)∈Glaze.table :=
    List.mem_of_getElem? (i:=4) rfl
  have ht : Tail s (i+1) [true] := by
    refine ⟨i,rfl,?_⟩
    intro j hj
    change j<1 at hj
    rw [show j=0 by omega,read_add,Nat.add_zero,hc]
    rfl
  have hr := Glaze.One.remaining hx ht (15-i)
  rw [show i+1+(15-i)=16 by omega] at hr
  change Glaze.One.score s 16≤Glaze.One.score s (i+1)+16+7*(15-i) at hr
  unfold Glaze.One.score at hr
  have := h.last
  have := h.budget 16
  have := dark hw hc
  have := limit h (by omega : 5≤i+1)
  omega

#print axioms make
#print axioms pair
#print axioms square
#print axioms turn
#print axioms stay
end LangtonsAnt.Oblique.Clock.Snow.Tiny
