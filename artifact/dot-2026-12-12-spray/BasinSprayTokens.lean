import BasinSprayReplay

/-!
# Charging first black queries without any finiteness hypothesis

Each listed site issues a token at each of the nine possible column
starts. The multiplicity is four for a six-site lower bound: a
contaminated cut still contributes two genuine distinct queries.
-/
namespace LangtonsAnt.Basin.Spray

def strip (D : List Point) := D.flatMap fun p =>
  (List.range 9).map fun j : Nat => (p.1-(j:Int),p.2)

def copies (D : List Point) : Nat → List Point
  | 0 => []
  | k+1 => D ++ copies D k

def tokens (L D : List Point) (k : Nat) := L ++ copies (strip D) k

variable {s : State} {N r : Nat} {X Y : Int} {L D : List Point}

theorem bill_append (A B : List Point) (z : Int) :
    bill (A++B) z=bill A z+bill B z := by
  simp [bill]

theorem strip_size (D : List Point) : (strip D).length=9*D.length := by
  induction D with
  | nil => rfl
  | cons p D ih =>
    unfold strip at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,List.length_cons]
    omega

theorem copies_size (D : List Point) (k : Nat) : (copies D k).length=k*D.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem copies_bill (D : List Point) (k : Nat) (X : Int) :
    bill (copies D k) X=k*bill D X := by
  induction k with
  | zero => simp [copies,bill]
  | succ k ih => rw [copies,bill_append,ih,Nat.succ_mul,Nat.add_comm]

theorem token_size (L D : List Point) (k : Nat) :
    (tokens L D k).length=L.length+k*9*D.length := by
  rw [tokens,List.length_append,copies_size,strip_size,Nat.mul_assoc]

theorem token_bill (L D : List Point) (k : Nat) (X : Int) :
    bill (tokens L D k) X=bill L X+k*bill (strip D) X := by
  rw [tokens,bill_append,copies_bill]

theorem pays (hD : Drawn s N D) (hr : r≤N) (ht : Taint s X r) :
    1≤bill (strip D) X := by
  obtain ⟨i,hi,hl,hu,hb⟩ := ht
  let p := (run s i).pos
  have hp : p∈D := hD _ (by omega) hb
  have hj : (p.1-X).toNat<9 := by dsimp [p];omega
  apply at_least (L:=strip D) X [p.2] (by simp)
  intro y hy
  obtain rfl : y=p.2 := by simpa using hy
  exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr
    ⟨_,List.mem_range.mpr hj,Prod.ext (by dsimp [p];omega) rfl⟩⟩

theorem two (hs : s.pos.1<X) (he : X+9≤(run s N).pos.1)
    (hL : Covers s N L) : 2≤bill L X := by
  obtain ⟨i,hi,hc⟩ := crossing hs (by omega : X≤(run s N).pos.1)
  have hi' : i<N := by
    have hx := hc.1
    by_cases h : i=N
    · rw [h] at hx; omega
    · omega
  let y := (run s i).pos.2
  have h0 : Hit s N X y := ⟨i,hi',Prod.ext hc.1 rfl⟩
  obtain ⟨z,hz,hne⟩ : ∃ z, Hit s N X z ∧ z≠y := by
    rcases partner hs he h0 with hl|hr
    · exact ⟨_,hl,by omega⟩
    · exact ⟨_,hr,by omega⟩
  apply at_least X [z,y] (by simp [hne])
  intro w hw
  have hh : Hit s N X w := by
    rcases List.mem_cons.mp hw with rfl|hw
    · exact hz
    · rw [List.mem_singleton.mp hw];exact h0
  obtain ⟨j,hj,hp⟩ := hh
  rw [←hp]
  exact hL _ hj

theorem charged (hs : s.pos.1<X) (he : X+9≤(run s N).pos.1)
    (hL : Covers s N L) (hD : Drawn s N D) : 6≤bill (tokens L D 4) X := by
  rw [token_bill]
  obtain ⟨r,hr,hh⟩ := crossing (by omega : s.pos.1<X+9) he
  rcases six_or_tainted hs hh hr hL with h|h
  · omega
  · have := pays hD hr h
    have := two hs he hL
    omega

theorem footprint (hL : Covers s N L) (hD : Drawn s N D) :
    6*((run s N).pos.1-s.pos.1-9).toNat≤L.length+36*D.length := by
  rw [←token_size L D 4]
  apply accumulate (s.pos.1+1)
  intro c hc hc'
  exact charged (by omega) (by omega) hL hD

end LangtonsAnt.Basin.Spray
