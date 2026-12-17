import BasinWeirGroup

/-!
# Improved occupancy of four ranks above a run

A run of m consecutive exposed contacts pays 8m + 2 floor(m/3)
distinct query times in the original four-rank fence. It may
end at an occupied outside contact. No extension of the fence,
time cutoff, translation or finite-support assumption is used.
-/
namespace LangtonsAnt.Basin.Weir
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina

variable {s : State} {q : Bool} {x r : Int} {m n L H : Nat}

theorem halo (a : Run s q x r m) (h : 1≤m) (p : Row s q (x+1) (r+2) m n) :
    Credit (m+n+(m+n+2)) (Fence s q x (x+m) r) := by
  have with_spare (g : ∃ i, Cove.Spare s q x r m i) :
      Credit (m+n+(m+n+2)) (Fence s q x (x+m) r) := by
    obtain ⟨i,hi⟩ := g
    have rest : Credit 1 (Cove.Spare s q x r m) :=
      ⟨[i],by simp,rfl,fun _ e => by rw [List.mem_singleton.mp e];exact hi⟩
    have u : Credit (m+n) (EvenLayer s q x r m) := by
      apply Credit.join a.chain.first p
      · exact fun _ e => .inl e
      · exact fun _ e => .inr ⟨e.1,by omega,e.2.2⟩
      intro i v w
      omega
    exact Cove.charged a u (by omega) rest
  by_cases w : At s q (x-1) (r-(x-1))
  · exact with_spare (Cove.west a w)
  by_cases b : At s q (x+m) (r-(x+m))
  · exact with_spare (Cove.east a b)
  exact Cove.stretch ⟨a.chain,w,b,a.rim.empty _ (by omega) (by omega),
    a.rim.empty _ (by omega) (by omega)⟩ h p

theorem price (a : Run s q x r m) (h : 1≤m) :
    Credit (8*m + 2*(m/3)) (Fence s q x (x+m) r) := by
  by_cases e : m=1
  · subst m;exact Cove.price_run a h
  have v := halo a h (high a (by omega))
  rwa [show m+(3*m+m/3-1)+(m+(3*m+m/3-1)+2)=8*m+2*(m/3) by omega] at v

theorem span (a : Run s q x r m) (h : 1≤m) :
    ∃ i j, Fence s q x (x+m) r i ∧ Fence s q x (x+m) r j ∧
       i+8*m+2*(m/3)≤j+1 := by
  obtain ⟨i,j,p,v,g⟩ := (price a h).span (by omega)
  exact ⟨i,j,p,v,by omega⟩

theorem window (a : Run s q x r m) (h : 1≤m)
    (within : ∀ i, Fence s q x (x+m) r i → L≤i ∧ i<H) :
    8*m+2*(m/3)≤H-L := by
  obtain ⟨i,j,p,v,g⟩ := span a h
  have := within i p
  have := within j v
  omega

end LangtonsAnt.Basin.Weir
