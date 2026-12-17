import BasinDamRoster

/-!
# Disjoint time credits and the number of selected runs

Every block contributes a single start. When two subintervals
are separated by one unselected column, the start and hit
rosters concatenate; the lost column pays for the second
boundary allowance. The two four-rank fences are disjoint
without using the occupancy of the omitted column.
-/
namespace LangtonsAnt.Basin.Dam
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina

def Paid (s : State) (q : Bool) (A B r : Int) (P : Int → Prop) : Prop :=
  ∃ hits starts k, Roster P A B hits ∧ Roster (Head P) A B starts ∧
    ((starts.length+hits.length : Nat) : Int) ≤ B-A+1 ∧
    4*hits.length ≤ k ∧ 14*hits.length ≤ 3*k+4*starts.length ∧
    Credit (2*k) (Fence s q A B r)

variable {s : State} {q : Bool} {A B C r : Int} {m : Nat} {P : Int → Prop}

theorem Paid.run (a : Run s q A r m) (h : 1≤m) (gap : ¬P (A-1))
    (p : ∀ t, A≤t → t<A+m → P t) : Paid s q A (A+m) r P := by
  obtain ⟨l,u,v⟩ := consecutive p
  have z := Dike.comparison h
  unfold Dike.tariff at z
  refine ⟨_,_,m+Dike.peaks m+1,u,unique p h gap,?_,?_,?_,Dike.price a h⟩
  all_goals first | omega | (simp only [List.length_cons,List.length_nil];omega)

theorem Paid.none (s : State) (q : Bool) (A r : Int) (P : Int → Prop) : Paid s q A A r P :=
  ⟨_,_,0,empty P A,empty (Head P) A,by simp,by simp,by simp,[],.nil,rfl,by simp⟩

theorem Paid.skip (b : Paid s q (A+1) B r P) (e : ¬P A) : Paid s q A B r P := by
  obtain ⟨_,_,k,p,t,c,d,f,ts,hw,ht,hp⟩ := b
  exact ⟨_,_,k,p.skip e,t.skip (fun v => e v.1),by omega,d,f,ts,hw,ht,
    fun i h => (hp _ h).extend (by omega) (by omega)⟩

theorem Paid.join (a : Paid s q A C r P) (b : Paid s q (C+1) B r P)
    (l : A≤C) (h : C<B) (e : ¬P C) : Paid s q A B r P := by
  obtain ⟨_,_,i,p,t,c,d,f,u⟩ := a
  obtain ⟨_,_,j,v,g,w,z,y,b⟩ := b
  refine ⟨_,_,i+j,p.join v l h e,t.join g l h (fun hv => e hv.1),?_,?_,?_,?_⟩
  · simp only [List.length_append];omega
  · simp only [List.length_append];omega
  · simp only [List.length_append];omega
  rw [Nat.mul_add]
  exact Credit.join u b (fun _ q => q.extend (by omega) (by omega))
    (fun _ q => q.extend (by omega) (by omega))
    (fun _ q v => q.separate v (by omega))

end LangtonsAnt.Basin.Dam
