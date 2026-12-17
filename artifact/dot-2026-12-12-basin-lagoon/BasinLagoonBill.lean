import BasinEstuaryReport

/-!
# Crediting only peaks above a selected low

We retain the actual query times on signed rank r+2 and at column
t+1 for a *selected* lower contact t. Other phases do not pay.
-/
namespace LangtonsAnt.Basin.Lagoon
open Grid Gulf Pier Jetty Buoy Quay Marina Delta Estuary

open Dam

def Peak (s : State) (q : Bool) (A B r : Int) (F : Int → Prop) (i : Nat) :=
  A+1≤(run s i).pos.1 ∧ (run s i).pos.1≤B ∧ rank s q i=r+2 ∧ F ((run s i).pos.1-1)

def Bill (s : State) (q : Bool) (A B r : Int) (F : Int → Prop) : Prop :=
  ∃ hits heads k, Roster F A B hits ∧ Roster (Head F) A B heads ∧
    3*hits.length ≤ k+heads.length ∧ 11*hits.length ≤ 3*k+7*heads.length ∧
    Credit k (Peak s q A B r F)

variable {s : State} {q : Bool} {A B C r : Int} {m : Nat} {F : Int → Prop}

theorem Bill.run (a : Run s q A r m) (h : 1≤m) (gap : ¬F (A-1))
    (p : ∀ t, A≤t → t<A+m → F t) : Bill s q A (A+m) r F := by
  obtain ⟨_,u,v⟩ := consecutive p
  obtain ⟨z,g,j,t⟩ := Dike.high a h
  refine ⟨_,_,Dike.peaks m,u,Dam.unique p h gap,?_,?_,z,g,j,?_⟩
  · simp only [List.length_cons,List.length_nil,Dike.peaks];omega
  · simp only [List.length_cons,List.length_nil,Dike.peaks];omega
  intro i hi
  have := t i hi
  exact ⟨this.1,by omega,this.2.2,p _ (by omega) (by omega)⟩

theorem Bill.none (s : State) (q : Bool) (A r : Int) (F : Int → Prop) : Bill s q A A r F :=
  ⟨_,_,0,Dam.empty F A,Dam.empty (Head F) A,by simp,by simp,[],.nil,rfl,by simp⟩

theorem Bill.skip (b : Bill s q (A+1) B r F) (e : ¬F A) : Bill s q A B r F := by
  obtain ⟨_,_,k,p,t,d,f,ts,hw,ht,hp⟩ := b
  refine ⟨_,_,k,p.skip e,t.skip (fun v => e v.1),d,f,ts,hw,ht,?_⟩
  intro i h
  have v := hp _ h
  exact ⟨Int.le_trans (by omega) v.1,v.2⟩

theorem Bill.join (a : Bill s q A C r F) (b : Bill s q (C+1) B r F)
    (l : A≤C) (h : C<B) (e : ¬F C) : Bill s q A B r F := by
  obtain ⟨_,_,i,p,t,d,f,u⟩ := a
  obtain ⟨_,_,j,v,g,z,y,b⟩ := b
  refine ⟨_,_,i+j,p.join v l h e,t.join g l h (fun hv => e hv.1),?_,?_,?_⟩
  · simp only [List.length_append];omega
  · simp only [List.length_append];omega
  apply Credit.join u b
  · intro i w
    exact ⟨w.1,Int.le_trans w.2.1 (by omega),w.2.2⟩
  · intro i w
    exact ⟨Int.le_trans (by omega) w.1,w.2⟩
  intro i x y
  have := x.2.1
  have := y.1
  omega

end LangtonsAnt.Basin.Lagoon
