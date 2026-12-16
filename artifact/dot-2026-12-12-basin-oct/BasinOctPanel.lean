import BasinOctShores

/-! Finite-piece certificate assembly, one segment at a time. -/
namespace LangtonsAnt.Basin.Oct

def rowOK (f : Form) (a : Int) (u : Nat) (A : List Nat) (m : Nat) :=
  decide (m &&& u=m) && (List.range f.height).all fun i =>
    if (i:Int)%2=a ∧ (i:Int)≠f.hole then march f A 140 m (0,(i:Int)) .east else true

def segment (f : Form) (a : Int) (u : Nat) (A : List Nat) (i n : Nat) :=
  ((A.drop i).take n).all (rowOK f a u A)

variable {f : Form} {a : Int} {u i j k : Nat} {A : List Nat}

theorem join (h : segment f a u A i j=true) (g : segment f a u A (i+j) k=true) :
    segment f a u A i (j+k)=true := by
  unfold segment at *
  rw [List.take_add,List.all_append,h,List.drop_drop,g];rfl

theorem done_list (he : A.length=k) (hm : marked f u=true) (hz : A.contains 0=true)
    (h : segment f a u A 0 k=true) : Valid f a u A=true := by
  subst k
  rw [Valid,hm,hz,Bool.true_and,Bool.true_and]
  simpa [segment,rowOK] using h

theorem signs {f : Form} {u₀ u₁ : Nat} {A₀ A₁ : List Nat}
    (hz : Valid f 0 u₀ A₀=true) (ho : Valid f 1 u₁ A₁=true) : Ready f := by
  intro a h0 h1
  rcases show a=0 ∨ a=1 by omega with rfl|rfl
  · exact ⟨_,_,hz⟩
  · exact ⟨_,_,ho⟩

end LangtonsAnt.Basin.Oct
