import BasinGulfDrop

/-!
# Unbounded descent yields exact fourteen-gap records

Far beyond a chosen starting column A, select the first column
dipping below a sufficiently low threshold. All visits at the
chosen column are below its actual minimum plus fourteen, since
the axial cap is at most eleven. On the way to the column's first
crossing a unit rank step must therefore meet the exact anchor.
-/
namespace LangtonsAnt.Basin.Gulf
open Reed Grid Cone

def Sinks (s : State) (w : Nat) (q : Bool) :=
  Samples s w q (fun k r => r≤k)

variable {s : State} {q : Bool} {w T : Nat} {A X y : Int}

theorem very_low (a : Abyss s q) (g : Gone s q) (A k : Int) :
    ∃ t z, A≤t ∧ At s q t z ∧ t+z≤k := by
  obtain ⟨T,hT⟩ := g A
  obtain ⟨i,hi⟩ := a (min k (rank s q 0-T))
  have := rank_bound s q i
  obtain ⟨t,z,ht,hz,hp⟩ := at_time s q i
  have := (hT i (by omega)).1
  exact ⟨t,z,by omega,hp,by omega⟩

theorem Drop.cross (d : Drop s q A X y) (h : Cap s w) (hw : w≤11)
    (hT : ∀ n, T≤n → A≤(run s n).pos.1)
    (hx : (run s T).pos.1<X) (hr : X+y+14≤rank s q T)
    (j : Nat) (hj : T≤j) (hj' : (run s j).pos.1=X) :
    ∃ x a, A≤x ∧ x<X ∧ At s q x a ∧ x+a=X+y+14 := by
  have hu : X≤(run (run s T) (j-T)).pos.1 := by
    rw [←run_add,show T+(j-T)=j by omega,hj'];exact Int.le_refl _
  obtain ⟨m,_,hm,hb⟩ := Spray.crossing hx hu
  rw [←run_add] at hm
  obtain ⟨t,b,ht,he,hp⟩ := at_time s q (T+m)
  have hlow : rank s q (T+m)<X+y+14 := by
    rw [ht,hm] at hp
    have := h.thin.signed d.low hp
    omega
  obtain ⟨n,hn,hc,heq⟩ := interpolate (by omega : T≤T+m) hr hlow
  have hn' := hb (n-T) (by omega)
  rw [←run_add,show T+(n-T)=n by omega] at hn'
  obtain ⟨x,a,hx',ha,hq⟩ := at_time s q n
  have := hT n hn
  exact ⟨x,a,by omega,by omega,hq,by omega⟩

theorem sinks (h : Cap s w) (hw : w≤11) (hf : FiniteSupport s.board)
    (g : Gone s q) (a : Abyss s q) : Sinks s w q := by
  intro B k
  obtain ⟨C,hC,hc⟩ := DiagonalStrip.fresh_east_cut hf
  let A := max B C
  have ha : B≤A ∧ C≤A := by unfold A;omega
  obtain ⟨T,hT⟩ := g A
  obtain ⟨U,hU⟩ := g ((run s T).pos.1+1)
  let J := max T U
  have hu : T≤J ∧ U≤J := by unfold J;omega
  let L := min k (min (rank s q 0-J) (rank s q T-14))
  obtain ⟨X,y,d,hl⟩ := first_drop h (very_low a g A L)
  obtain ⟨j,hj,hj'⟩ := at_rank d.low
  have := rank_bound s q j
  unfold L at hl
  have hjT : T≤j := by omega
  have := (hU j (by omega)).1
  obtain ⟨x,b,hx,he,hb,hr⟩ := d.cross h hw
    (fun n hn => (hT n hn).1) (by omega) (by omega) j hjT hj
  exact ⟨x,b,X,y,by omega,d.sharp h hw (by omega)
    (fun p hp => hc _ (by omega)) hx (by omega) hb hr,by omega⟩

theorem Sinks.deep (h : Sinks s w q) (A K : Int) :
    ∃ x a X y, A≤x ∧ Sharp s w q x a X y ∧ x+a≤K ∧ X+y≤K-14 := by
  obtain ⟨x,a,X,y,hx,b,hl⟩ := h A (K-14)
  have := b.gap
  exact ⟨x,a,X,y,hx,b,by omega,hl⟩

end LangtonsAnt.Basin.Gulf
