import QuillRead

/-!
# Padding a distinguishing continuation at no extra initial ink cost

The allowed script has a realization with all its ones initially
black, since all queries of that script are distinct. To fill a
longer horizon, continue on that same initial board.
-/
namespace LangtonsAnt.Pigment.Quill
open Calyx Ledger Orchid
set_option maxHeartbeats 1000000
variable {xs ys : List Bool} {C n : Nat}

theorem shelf_ink (r : Nat) : (shelf r).count true=2*r+3 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [shelf,List.count_append,ih,show (tile false).count true=2 by rfl]
    omega

theorem test_ink (r : Nat) : (test r).count true=2*r+8 := by
  rw [test,path,List.count_append,List.count_append,shelf_ink,
    show ladder.count true=5 by rfl,show [false].count true=0 by rfl]
  omega

theorem affordable (l r : List Bool) (h : 4*(l++false::r).length+6≤C) :
    let zs := write (l++false::r)++test r.length
    zs∈Gloss.dictionary zs.length C := by
  let zs := write (l++false::r)++test r.length
  have u : Real zs := (identify l r false).mpr rfl
  have d : (walk (0,0) .east zs).Nodup := by
    unfold zs
    rw [test,←List.append_assoc]
    exact downward _ _ _
  have a : Prism.dark zs≤C := by
    rw [(simple d).2]
    unfold zs
    rw [List.count_append,row_ink,test_ink]
    simp only [List.length_append,List.length_cons] at h ⊢
    omega
  exact Gloss.at_most.mpr ⟨model zs,a,(Gloss.sound u).1⟩

theorem pad (a : xs∈Gloss.dictionary xs.length C) (w : xs.length≤n) :
    ∃ rest, xs.length+rest.length=n ∧ xs++rest∈Gloss.dictionary n C := by
  obtain ⟨f,b,h⟩ := Gloss.at_most.mp a
  let rest := tape (run f.toState xs.length) (n-xs.length)
  have k : xs.length+(n-xs.length)=n := by omega
  have e : tape f.toState n=xs++rest := by
    have y := Gloss.split_tape f.toState xs.length (n-xs.length)
    rw [k,h] at y
    exact y
  exact ⟨rest,by simpa [rest,tape] using k,Gloss.at_most.mpr ⟨f,b,e⟩⟩

theorem refuse (a : xs++ys∈Gloss.dictionary n C) : Real xs := by
  have m := (Gloss.sound a).1
  have l : (xs++ys).length=n := by rw [←m];simp [tape]
  apply (split_real (ys:=ys) ?_).1
  unfold Real
  rw [l]
  exact Prism.tree_iff.mpr ⟨_,m⟩

theorem distinguish (l r t : List Bool) (e : r.length=t.length)
    (w : (l++false::r).length=n) (h : 4*n+6≤C) :
    ∃ zs : List Bool, zs.length=4*n+10 ∧
      write (l++false::r)++zs∈Gloss.dictionary (8*n+10) C ∧
      ¬ Real (write (l++true::t)++zs) := by
  have a := affordable l r (C:=C) (by omega)
  have Len : (write (l++false::r)++test r.length).length≤8*n+10 := by
    rw [List.length_append,write_len,test_len]
    rw [List.length_append,List.length_cons] at w ⊢
    omega
  obtain ⟨rest,g,v⟩ := pad a Len
  refine ⟨test r.length++rest,?_,?_,?_⟩
  · rw [List.length_append,write_len,w] at g
    rw [List.length_append]
    omega
  · rwa [←List.append_assoc]
  rw [←List.append_assoc,e]
  intro bad
  exact Bool.false_ne_true ((identify l t true).mp (split_real bad).1).symm

#print axioms test_ink
#print axioms affordable
#print axioms pad
#print axioms refuse
#print axioms distinguish
end LangtonsAnt.Pigment.Quill
