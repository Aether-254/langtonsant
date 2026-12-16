import BasinShelfDelay

/-!
# Cofinal exact gaps forced by signed first deficiencies

For each fixed record, choose a time t at the low end of its
frontier and the first time N after t reaching X+12. Our two
witnesses are strictly before N. They need not both be after t,
nor does N have to be the first arrival at X+12 since time zero.
-/
namespace LangtonsAnt.Basin.Cone.Shelf
open Grid Spray

def Passage (s : State) (X : Int) (t N : Nat) :=
  t<N ∧ (run s N).pos.1=X+12 ∧ ∀ j, t≤j → j<N → (run s j).pos.1<X+12

structure Event (s : State) (q : Bool) (X y : Int) (T t N i j : Nat) : Prop where
  single : Cape.Single s q X y
  low : (run s t).pos=(X,sign q y)
  late : T≤t
  bound : Passage s X t N
  origin : T≤i
  order : i<j
  before : j<N
  shelf : X≤(run s i).pos.1 ∧ (run s i).pos.1<X+12
  same : (run s i).pos.1=(run s j).pos.1
  distance : ((run s j).pos.2-(run s i).pos.2).natAbs=9

variable {s : State} {T t N : Nat} {X y : Int} {q : Bool}

theorem passage (he : East s) (h : (run s t).pos.1=X) : ∃ N, Passage s X t N := by
  obtain ⟨M,hm⟩ := he (max (X+12) (s.pos.1+t+1))
  have ht := prefix_bound s M
  have hh : X+12≤(run (run s t) (M-t)).pos.1 := by
    rw [←run_add,show t+(M-t)=M by omega]
    omega
  obtain ⟨r,_,hr⟩ := crossing (by omega : (run s t).pos.1<X+12) hh
  have hn : 0<r := by
    apply Nat.pos_of_ne_zero
    intro h₀
    have := hr.1
    rw [h₀,run_zero] at this
    omega
  refine ⟨t+r,by omega,by rw [run_add];exact hr.1,?_⟩
  intro j hj hk
  have := hr.2 (j-t) (by omega)
  rwa [←run_add,show t+(j-t)=j by omega] at this

theorem event (tab : Closed 8 q) (ht : Cape.Tight s) (he : East s)
    (h : Cape.Single s q X y) (hT : s.pos.1+T≤X) : ∃ t N i j, Event s q X y T t N i j := by
  obtain ⟨t,hp⟩ := h.low
  have hx : (run s t).pos.1=X := by rw [hp]
  obtain ⟨N,hN⟩ := passage he hx
  obtain ⟨i,j,hij,hj,hl,hr,ha,hg⟩ := single tab ht h ⟨t,hN.1,hp⟩ (Int.le_of_eq hN.2.1.symm)
  have := prefix_bound s t
  have := prefix_bound s i
  exact ⟨t,N,i,j,h,hp,by omega,hN,by omega,hij,hj,⟨hl,hr⟩,ha,hg⟩

theorem cofinal (tab : Closed 8 q) (ht : Cape.Tight s) (h : Cape.Records s q)
    (A : Int) (T : Nat) :
    ∃ x a X y t N i j, A≤x ∧ Cape.Breach s q x a X y ∧ Cape.Bounce s q X y ∧
      Event s q X y T t N i j := by
  obtain ⟨x,a,X,y,hx,hb,hu,hr⟩ := h (max A (s.pos.1+T))
  have := hb.right
  obtain ⟨t,N,i,j,h₁⟩ := event tab ht h.east hu (T:=T) (by omega)
  exact ⟨x,a,X,y,t,N,i,j,by omega,hb,hr,h₁⟩

end LangtonsAnt.Basin.Cone.Shelf
