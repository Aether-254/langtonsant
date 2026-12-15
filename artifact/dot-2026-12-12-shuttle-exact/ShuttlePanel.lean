import ShuttleRail

/-!
# Exact row counts for finite shuttle reserves

A panel records only the first h rows. The fixed-width representation
is converted into a duplicate-free list of (port,row) pairs.
-/
namespace LangtonsAnt.Shuttle

theorem injective_list {α β : Type} {l : List α} (h : l.Nodup) (f : α → β)
    (hf : ∀ x y, f x=f y → x=y) : (l.map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun ha he => ha (hf _ _ he)) h

abbrev Slot := Port × Nat

def nextSlot (s : Slot) := (s.1,s.2+1)

def panel (r : Ray) : Nat → List Slot
  | 0 => []
  | k+1 => ((List.finRange 5).filter (r 0)).map (fun i => (i,0)) ++
      (panel (fun j => r (j+1)) k).map nextSlot

theorem panel_nodup (r : Ray) (n : Nat) : (panel r n).Nodup := by
  induction n generalizing r with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [panel,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · exact injective_list ((List.nodup_finRange 5).sublist List.filter_sublist) _
        (fun x y h => congrArg Prod.fst h)
    · apply injective_list (ih _)
      rintro ⟨a,b⟩ ⟨x,y⟩ he
      simpa [nextSlot] using he
    · intro a ha b hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
      simp [nextSlot]

theorem panel_mem (r : Ray) (n : Nat) (i : Port) (j : Nat) :
    (i,j) ∈ panel r n ↔ j<n ∧ r j i=true := by
  induction n generalizing r j with
  | zero => simp [panel]
  | succ n ih =>
    rw [panel,List.mem_append,List.mem_map,List.mem_map]
    cases j with
    | zero => simp [nextSlot,List.mem_finRange]
    | succ j =>
      simp only [Prod.mk.injEq,nextSlot,Nat.succ.injEq]
      constructor
      · rintro (⟨x,_,_,he⟩ | ⟨⟨x,k⟩,hk,rfl,rfl⟩)
        · contradiction
        · obtain ⟨hl,hb⟩ := (ih _ _).mp hk
          exact ⟨by omega,hb⟩
      · rintro ⟨hl,hb⟩
        exact Or.inr ⟨(i,j),(ih _ _).mpr ⟨by omega,hb⟩,rfl,rfl⟩

def pop (a : Ink) := ((List.finRange 5).filter a).length

theorem panel_cons (a : Ink) (r : Ray) (n : Nat) :
    (panel (a ▻ r) (n+1)).length = pop a + (panel r n).length := by
  rw [panel,List.length_append,List.length_map,List.length_map]
  rfl

def neg (a : Ink) : Ink := fun i => !(a i)

theorem invert_cons (a : Ink) (r : Ray) : invert (a ▻ r) = neg a ▻ invert r := by
  funext k i
  cases k <;> rfl

theorem reserve_len (r : Ray) (n : Nat) :
    (panel (reserve n r) (2*n)).length = 6*n ∧
    (panel (invert (reserve n r)) (2*n)).length = 4*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [reserve,show 2*(n+1)=2*n+1+1 by omega,invert_cons,invert_cons,
      panel_cons,panel_cons,panel_cons,panel_cons,ih.1,ih.2,
      show pop (mask 9)=2 by decide,show pop (mask 23)=4 by decide,
      show pop (neg (mask 9))=3 by decide,show pop (neg (mask 23))=1 by decide]
    omega

theorem upper_len (r : Ray) (n : Nat) :
    (panel (live (n+1) r) (2*n+5)).length=6*n+12 := by
  rw [live,show 2*n+5=2*(n+1)+1+1+1 by omega,panel_cons,panel_cons,panel_cons,
    (reserve_len _ _).1,show pop (mask 10)=2 by decide,
    show pop (mask 6)=2 by decide,show pop (mask 17)=2 by decide]
  omega

theorem lower_len (r : Ray) (n : Nat) :
    (panel (invert (mask 4 ▻ live n r)) (2*n+4)).length=4*n+13 := by
  rw [live,show 2*n+4=2*n+1+1+1+1 by omega,invert_cons,invert_cons,invert_cons,invert_cons,
    panel_cons,panel_cons,panel_cons,panel_cons,
    (reserve_len _ _).2,show pop (neg (mask 4))=4 by decide,show pop (neg (mask 10))=3 by decide,
    show pop (neg (mask 6))=3 by decide,show pop (neg (mask 17))=3 by decide]
  omega

theorem reserve_tail (r : Ray) (n k : Nat) : reserve n r (k+2*n)=r k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show k+2*(n+1)=k+2*n+1+1 by omega,reserve,cons,cons,ih]

end LangtonsAnt.Shuttle
