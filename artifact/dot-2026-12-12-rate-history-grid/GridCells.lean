import GridFinite

/-!
# Enumerating the clipped tuples
-/
namespace LangtonsAnt.FinitePassage.Span.History.Grid

def interval (a b : Int) : List Int :=
  (List.range (b+1-a).toNat).map (fun i : Nat => a+i)

theorem interval_mem {a b x : Int} : x ∈ interval a b ↔ a≤x ∧ x≤b := by
  simp only [interval,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,_,rfl⟩
    omega
  intro h
  exact ⟨(x-a).toNat,by omega,by omega⟩

theorem interval_nodup (a b : Int) : (interval a b).Nodup :=
  image _ List.nodup_range (fun _ _ _ _ h => by omega)

theorem interval_length {a b : Int} (h : a≤b) :
    (interval a b).length=(b-a).toNat+1 := by
  rw [interval,List.length_map,List.length_range]
  omega

def boxes (a b : Box) : List Box :=
  (cart (interval b.a a.a) (cart (interval a.b b.b)
    (cart (interval b.c a.c) (interval a.d b.d)))).map
      (fun t => ⟨t.1,t.2.1,t.2.2.1,t.2.2.2⟩)

def volume (a b : Box) : Nat :=
  ((a.a-b.a).toNat+1)*(((b.b-a.b).toNat+1)*
    (((a.c-b.c).toNat+1)*((b.d-a.d).toNat+1)))

theorem boxes_mem {a b p : Box} : p ∈ boxes a b ↔ Cell a b p := by
  rw [boxes,List.mem_map]
  constructor
  · rintro ⟨⟨w,e,l,u⟩,h,rfl⟩
    simp only [cart_mem,interval_mem] at h
    dsimp only [Cell,Covers];omega
  intro h
  refine ⟨(p.a,p.b,p.c,p.d),?_,rfl⟩
  simp only [cart_mem,interval_mem]
  unfold Cell Covers at h;omega

theorem boxes_nodup (a b : Box) : (boxes a b).Nodup := by
  apply image _ (cart_nodup (interval_nodup _ _) (cart_nodup (interval_nodup _ _)
    (cart_nodup (interval_nodup _ _) (interval_nodup _ _))))
  rintro ⟨w,e,l,u⟩ _ ⟨w',e',l',u'⟩ _ h
  simpa only [Box.mk.injEq,Prod.mk.injEq] using h

theorem boxes_length {a b : Box} (h : Covers b a) :
    (boxes a b).length=volume a b := by
  rw [boxes,List.length_map,cart_length,cart_length,cart_length,
    interval_length h.1.1,interval_length h.1.2,interval_length h.2.1,
    interval_length h.2.2]
  rfl

end LangtonsAnt.FinitePassage.Span.History.Grid

#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.interval_mem
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.interval_nodup
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.interval_length
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.boxes_mem
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.boxes_nodup
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.boxes_length
