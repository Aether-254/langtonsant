import BasinLockCharge

/-!
# Only genuinely clipped runs incur discounts

Track a debit count d bounded simultaneously by the number of
starts and by the number of broken slab sides. Every interior
gap clears both of the new sides introduced at a split.
-/
namespace LangtonsAnt.Basin.Lock
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Dam

variable {s : State} {q : Bool} {A B C r : Int} {m : Nat} {P : Int → Prop}

def Book (s : State) (q : Bool) (A B r : Int) (P : Int → Prop) : Prop :=
  ∃ hits starts d k, Roster P A B hits ∧ Roster (Head P) A B starts ∧
    ((starts.length+hits.length : Nat) : Int) ≤ B-A+1 ∧
    d≤starts.length ∧ d≤edge s q r A + edge s q r B ∧
    8*hits.length≤k ∧ 9*hits.length≤k+2*d ∧
    28*hits.length≤3*k+3*starts.length+5*d ∧ Credit k (Fence s q A B r)

theorem Book.run (a : Run s q A r m) (h : 1≤m) (gap : ¬P (A-1))
    (p : ∀ t, A≤t → t<A+m → P t) : Book s q A (A+m) r P := by
  obtain ⟨l,u,v⟩ := consecutive p
  obtain ⟨d,k,g,b,z,t,c,f⟩ := discount a h
  exact ⟨_,_,d,k,u,unique p h gap,by simp;omega,by simp;omega,b,
    by omega,by omega,by simp;omega,f⟩

theorem Book.none (s : State) (q : Bool) (A r : Int) (P : Int → Prop) : Book s q A A r P :=
  ⟨_,_,0,0,empty P A,empty (Head P) A,by simp,by simp,by simp,by simp,by simp,by simp,
    [],.nil,rfl,by simp⟩

theorem Book.skip (b : Book s q (A+1) B r P) (e : ¬P A) (g : ¬seen s q r A) :
    Book s q A B r P := by
  obtain ⟨_,_,d,k,p,t,c,i,j,v,z,f,ts,hw,ht,hp⟩ := b
  have := clear g
  exact ⟨_,_,d,k,p.skip e,t.skip (fun v => e v.1),by omega,i,by omega,v,z,f,ts,hw,ht,
    fun i h => (hp _ h).extend (by omega) (by omega)⟩

theorem Book.join (a : Book s q A C r P) (b : Book s q (C+1) B r P)
    (l : A≤C) (h : C<B) (e : ¬P C) (gap : ¬seen s q r C) : Book s q A B r P := by
  obtain ⟨_,_,d,i,p,t,c,ai,aj,ak,al,am,u⟩ := a
  obtain ⟨_,_,f,j,v,g,w,bi,bj,bk,bl,bm,b⟩ := b
  have := clear gap
  refine ⟨_,_,d+f,i+j,p.join v l h e,t.join g l h (fun hv => e hv.1),
    ?_,?_,by omega,?_,?_,?_,?_⟩
  all_goals first | (simp only [List.length_append];omega) | skip
  exact Credit.join u b (fun _ q => q.extend (by omega) (by omega))
    (fun _ q => q.extend (by omega) (by omega))
    (fun _ q v => q.separate v (by omega))

end LangtonsAnt.Basin.Lock
