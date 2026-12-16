import SignLocalChain

/-!
# Finite roster of all persistent lines

A line uses two different phases in one common residue class mod q,
q dividing both 4 and P. Charging both orientations of every arc
improves the count by a factor of two. No bound on a line's offset
in terms of P is claimed here.
-/

namespace LangtonsAnt.SignTrace.Grid.Local

def Adj (s : State) (P r t : Nat) := Arc s P r t ∨ Arc s P t r

def tag (q : Nat) (x : Nat × Nat) := (x.1,drop (x.1/q) (x.2/q))

variable {s : State} {P q r t u v : Nat}

theorem Adj.sides (h : Adj s P r t) (hq : q∣P) (h4 : q∣4) :
    r<P ∧ t<P ∧ r%q=t%q ∧ r/q≠t/q := by
  have hh : r<P ∧ t<P ∧ r≠t ∧ r%q=t%q := by
    rcases h with h|h
    · exact ⟨h.bounds.1,h.bounds.2.1,h.bounds.2.2,h.color hq h4⟩
    exact ⟨h.bounds.2.1,h.bounds.1,Ne.symm h.bounds.2.2,(h.color hq h4).symm⟩
  obtain ⟨hr,ht,hne,hm⟩ := hh
  refine ⟨hr,ht,hm,?_⟩
  intro he
  have hh := Nat.mod_add_div r q
  rw [hm,he,Nat.mod_add_div] at hh
  exact hne hh.symm

theorem small (h : t<P) (hq : q∣P) (h4 : q∣4) : t/q<P/q := by
  have hh := stripe_bound (by omega : 0<P) hq h4 t
  rwa [stripe,Nat.mod_eq_of_lt h] at hh

theorem delete {a b c : Nat} (h : a≠b) (g : a≠c) (he : drop a b=drop a c) : b=c := by
  unfold drop at he
  repeat' first | omega | split at he

theorem reduced {a b n : Nat} (ha : a<n) (hb : b<n) (h : a≠b) : drop a b<n-1 := by
  unfold drop
  split <;> omega

theorem tags (h : Adj s P r t) (g : Adj s P u v) (hq : q∣P) (h4 : q∣4)
    (he : tag q (r,t)=tag q (u,v)) : (r,t)=(u,v) := by
  simp only [tag,Prod.mk.injEq] at he
  obtain ⟨rfl,he⟩ := he
  obtain ⟨_,_,hm,hne⟩ := h.sides hq h4
  obtain ⟨_,_,hn,hne'⟩ := g.sides hq h4
  have hh := delete hne hne' he
  have ha := Nat.mod_add_div t q
  rw [←hm,hn,hh,Nat.mod_add_div] at ha
  rw [ha]

theorem adjacency (s : State) (hq : q∣P) (h4 : q∣4) :
    ∃ I : List (Nat × Nat), I.Nodup ∧ I.length≤P*(P/q-1) ∧
      ∀ r t, (r,t)∈I ↔ Adj s P r t := by
  obtain ⟨I,hn,hl,he⟩ := roster (fun x : Nat × Nat => Adj s P x.1 x.2)
    (tag q) (table P q) (by
      rintro ⟨r,t⟩ ⟨u,v⟩ h g e
      exact tags h g hq h4 e)
  rw [Grid.size] at hl
  refine ⟨I,hn,hl,?_⟩
  intro r t
  rw [he]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  obtain ⟨hr,ht,_,hh⟩ := h.sides hq h4
  have ha := small hr hq h4
  have hb := small ht hq h4
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr hr,
    List.mem_map.mpr ⟨_,List.mem_range.mpr ?_,rfl⟩⟩
  exact reduced ha hb hh

theorem arcs (s : State) (hq : q∣P) (h4 : q∣4) :
    ∃ J : List (Nat × Nat), J.Nodup ∧ 2*J.length≤P*(P/q-1) ∧
      ∀ r t, (r,t)∈J ↔ Arc s P r t := by
  classical
  obtain ⟨I,hn,hl,he⟩ := adjacency s hq h4
  let J := I.filter fun x => decide (Arc s P x.1 x.2)
  have hh (r t : Nat) : (r,t)∈J ↔ Arc s P r t := by
    simp only [J,List.mem_filter,he,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨Or.inl h,h⟩⟩
  have hu : J.Nodup := hn.filter _
  have hm : (J++J.map Prod.swap).Nodup := by
    refine List.nodup_append.mpr ⟨hu,List.pairwise_map.mpr ?_,?_⟩
    · apply hu.imp
      intro a b h he
      change a.swap=b.swap at he
      exact h (by simpa using congrArg Prod.swap he)
    rintro ⟨r,t⟩ hr _ hx
    obtain ⟨⟨u,v⟩,ht,rfl⟩ := List.mem_map.mp hx
    intro eq
    cases eq
    exact ((hh _ _).mp hr).asymm ((hh _ _).mp ht)
  have hs : J++J.map Prod.swap ⊆ I := by
    intro x hx
    rcases List.mem_append.mp hx with ha|hb
    · exact (List.mem_filter.mp ha).1
    obtain ⟨⟨r,t⟩,hy,rfl⟩ := List.mem_map.mp hb
    exact (he t r).mpr (Or.inr ((hh r t).mp hy))
  have hw := hm.length_le_of_subset hs
  rw [List.length_append,List.length_map] at hw
  exact ⟨J,hu,by omega,hh⟩

theorem lines (s : State) (hq : q∣P) (h4 : q∣4) :
    ∃ L : List (Nat × Nat), L.Nodup ∧ 2*L.length≤P*(P/q-1) ∧
      ∀ r d, (r,d)∈L ↔ Line s P r d := by
  obtain ⟨J,_,hj,ha⟩ := arcs s hq h4
  obtain ⟨L,hn,hl,he⟩ := roster (fun x : Nat × Nat => Line s P x.1 x.2)
    (fun x => (x.1,(x.1+x.2)%P)) J (by
      rintro ⟨r,d⟩ ⟨t,e⟩ h g he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,hh⟩ := he
      dsimp only at h g
      rw [offset h g hh])
  refine ⟨L,hn,by omega,?_⟩
  intro r d
  rw [he]
  exact ⟨And.left,fun h => ⟨h,(ha _ _).mpr ⟨d,h,rfl⟩⟩⟩

end LangtonsAnt.SignTrace.Grid.Local
