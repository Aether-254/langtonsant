import SitePart

/-!
# A support budget for an arbitrary moving cross

The geometry in this file applies to any unit-step path satisfying
the two coordinate-span inequalities. It counts each vertex once.
-/

namespace LangtonsAnt.Mouth.Pocket.Ten.Track

variable {f : Nat → Vertex} {n M P : Nat} {X Y : Int} {cells : List Vertex}

def seen (f : Nat → Vertex) : Nat → List Vertex
  | 0 => []
  | t+1 => (seen f t).insert (f t)

theorem seen_mem {p : Vertex} : p∈seen f n ↔ ∃ t, t<n ∧ f t=p := by
  induction n with
  | zero => simp [seen]
  | succ n ih =>
    rw [seen,List.mem_insert_iff,ih]
    constructor
    · rintro (h|⟨t,ht,hp⟩)
      · exact ⟨n,by omega,h.symm⟩
      · exact ⟨t,by omega,hp⟩
    · rintro ⟨t,ht,hp⟩
      by_cases hn : t<n
      · exact Or.inr ⟨t,hn,hp⟩
      · left
        rw [show n=t by omega]
        exact hp.symm

theorem seen_nodup (f : Nat → Vertex) (n : Nat) : (seen f n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [seen,List.insert]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨by simpa using h,ih⟩

def leaks (X Y : Int) (f : Nat → Vertex) (n : Nat) : List Vertex :=
  (seen f n).filter fun p => decide ((p.1<X ∨ X+10≤p.1) ∧ (p.2<Y ∨ Y+10≤p.2))

theorem leak_iff {p : Vertex} :
    p∈leaks X Y f n ↔ (∃ t, t<n ∧ f t=p) ∧ Outside X Y p := by
  rw [leaks,List.mem_filter,seen_mem,decide_eq_true_eq]
  rfl

theorem leaks_nodup (X Y : Int) (f : Nat → Vertex) (n : Nat) :
    (leaks X Y f n).Nodup := (seen_nodup f n).sublist List.filter_sublist

/-- The exact coordinate inequality needed from the dynamics. -/
def Estimate (M : Nat) (X Y : Int) (f : Nat → Vertex) (n : Nat) (g : Vertex → Int) : Prop :=
  ∀ rows : List Int, (∀ i, i<n → Outside X Y (f i) → g (f i)∈rows) →
    ∀ i j, i≤n → j≤n → g (f i) ≤ g (f j) + 20*(M+rows.length) + 241

private theorem place {g : Vertex → Int} (hs : Estimate M X Y f n g)
    {rows : List Int} (hc : ∀ i, i<n → Outside X Y (f i) → g (f i)∈rows) :
    ∃ a : Int, ∀ i, i≤n → a≤g (f i) ∧ g (f i)<a+↑(20*(M+rows.length)+242) := by
  let vals := (List.range (n+1)).map fun t => g (f t)
  have hv : vals≠[] := List.ne_nil_of_mem (List.mem_map.mpr
    ⟨0,List.mem_range.mpr (by omega),rfl⟩)
  obtain ⟨j,hj,he⟩ := List.mem_map.mp (List.min_mem hv)
  refine ⟨vals.min hv,?_⟩
  intro i hi
  have lo : vals.min hv≤g (f i) := List.min_le_of_mem
    (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)
  have := hs rows hc i j hi (by have := List.mem_range.mp hj;omega)
  omega

private def rect (a b : Int) (w h : Nat) : List Vertex :=
  (List.range w).flatMap fun i : Nat =>
    (List.range h).map fun j : Nat => (a+i,b+j)

private theorem rect_length (a b : Int) (w h : Nat) : (rect a b w h).length=w*h := by
  unfold rect
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Nat.succ_mul]
    simp

private theorem rect_mem {a b : Int} {w h : Nat} {p : Vertex}
    (h₁ : a≤p.1) (h₂ : p.1<a+w) (h₃ : b≤p.2) (h₄ : p.2<b+h) :
    p∈rect a b w h := by
  apply List.mem_flatMap.mpr
  refine ⟨(p.1-a).toNat,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨(p.2-b).toNat,List.mem_range.mpr (by omega),
    by apply Prod.ext <;> dsimp only <;> omega⟩

theorem support_bound (hmov : ∀ i, UnitMove (f i) (f (i+1)))
    (hx : Estimate M X Y f n Prod.fst) (hy : Estimate P X Y f n Prod.snd)
    (hc : ∀ i, i<n → Outside X Y (f i) → (f i)∈cells) :
    (seen f n).length ≤ 201*cells.length + 200*(M+P) + 6040 := by
  obtain ⟨U,V,hl,huv⟩ := split_leaks hmov hc
  let xs := (f 0).1 :: (X-1) :: (X+10) :: U
  let ys := (f 0).2 :: (Y-1) :: (Y+10) :: V
  obtain ⟨a,ha⟩ := place hx (rows:=xs) (by
    intro i hi he
    simpa only [xs,List.mem_cons] using (huv i hi he).1)
  obtain ⟨b,hb⟩ := place hy (rows:=ys) (by
    intro i hi he
    simpa only [ys,List.mem_cons] using (huv i hi he).2)
  let w := 20*(M+xs.length)+242
  let h := 20*(P+ys.length)+242
  let cover := rect a Y w 10 ++ rect X b 10 h ++ cells
  have hsub : seen f n ⊆ cover := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := seen_mem.mp hp
    unfold cover
    rw [List.mem_append,List.mem_append]
    by_cases he : Outside X Y (f i)
    · exact Or.inr (hc i hi he)
    left
    have hi' : i≤n := by omega
    have ⟨ha₀,ha₁⟩ := ha i hi'
    have ⟨hb₀,hb₁⟩ := hb i hi'
    unfold Outside at he
    by_cases hr : Y≤(f i).2 ∧ (f i).2<Y+10
    · exact Or.inl (rect_mem ha₀ ha₁ hr.1 (by omega))
    · exact Or.inr (rect_mem (by omega) (by omega) hb₀ hb₁)
  have hlen := (seen_nodup f n).length_le_of_subset hsub
  simp only [cover,List.length_append,rect_length,w,h,xs,ys,List.length_cons] at hlen
  omega

theorem distinct_bound (hmov : ∀ i, UnitMove (f i) (f (i+1)))
    (hx : Estimate M X Y f n Prod.fst) (hy : Estimate P X Y f n Prod.snd) :
    (seen f n).length ≤ 201*(leaks X Y f n).length + 200*(M+P) + 6040 :=
  support_bound hmov hx hy (fun i hi he => leak_iff.mpr ⟨⟨i,hi,rfl⟩,he⟩)

end LangtonsAnt.Mouth.Pocket.Ten.Track
