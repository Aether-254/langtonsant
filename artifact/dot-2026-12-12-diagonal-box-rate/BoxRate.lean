import RateGain

/-! Range growth in a moving observation window combined with the
index-two parity constraint on the two diagonal coordinates. -/
namespace LangtonsAnt.RangePower.BoxRate
open Surge.Rate

def uv (u v : Int) : Point := ((u+v)/2,(u-v)/2)

def paired (u v : Int) (a b : Nat) : List Point :=
  (List.range (a/2)).flatMap fun (i : Nat) => (List.range b).map fun (j : Nat) =>
    let y := v+(j:Int)
    uv (u+2*(i:Int)+(y-u)%2) y

def tailRow (u v : Int) (a b : Nat) : List Point :=
  if a%2=0 then [] else
    (List.range ((b+1)/2)).map fun (j : Nat) =>
      let x := u+2*(a/2:Nat)
      uv x (v+2*(j:Int)+(x-v)%2)

def diagonalBox (u v : Int) (a b : Nat) : List Point :=
  paired u v a b ++ tailRow u v a b

private theorem paired_length (u v : Int) (a b : Nat) :
    (paired u v a b).length=(a/2)*b := by
  simp only [paired,List.length_flatMap,List.length_map,List.length_range]
  have h (xs : List Nat) : (xs.map (fun _ => b)).sum=xs.length*b := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simpa only [List.length_range] using h (List.range (a/2))

private theorem tail_length (u v : Int) (a b : Nat) :
    (tailRow u v a b).length=(a%2)*((b+1)/2) := by
  simp only [tailRow]
  split
  · rename_i h
    simp [h]
  · rename_i h
    have hi : a%2=1 := by omega
    simp [hi]

theorem diagonalBox_length (u v : Int) (a b : Nat) :
    (diagonalBox u v a b).length=(a*b+1)/2 := by
  rw [diagonalBox,List.length_append,paired_length,tail_length]
  have h := Nat.mod_add_div a 2
  have he : a=2*(a/2)+a%2 := by omega
  conv => rhs; rw [he]
  rw [Nat.add_mul,Nat.mul_assoc]
  by_cases q : a%2=0
  · rw [q,Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
    omega
  · have hi : a%2=1 := by omega
    rw [hi,Nat.one_mul,Nat.one_mul]
    omega

theorem mem_diagonalBox (u v : Int) (a b : Nat) (p : Point)
    (hu₀ : u≤p.1+p.2) (hu₁ : p.1+p.2<u+a)
    (hv₀ : v≤p.1-p.2) (hv₁ : p.1-p.2<v+b) :
    p∈diagonalBox u v a b := by
  let x := p.1+p.2
  let y := p.1-p.2
  let X := (x-u).toNat
  let Y := (y-v).toNat
  have hx : (X:Int)=x-u := Int.toNat_of_nonneg (by dsimp [x];omega)
  have hy : (Y:Int)=y-v := Int.toNat_of_nonneg (by dsimp [y];omega)
  have hXa : X<a := by dsimp [x] at hx;omega
  have hYb : Y<b := by dsimp [y] at hy;omega
  have hxy : uv x y=p := by
    apply Prod.ext <;> simp only [uv,x,y] <;> omega
  rw [diagonalBox,List.mem_append]
  by_cases H : X/2<a/2
  · left
    apply List.mem_flatMap.mpr
    refine ⟨X/2,List.mem_range.mpr H,List.mem_map.mpr ⟨Y,List.mem_range.mpr hYb,?_⟩⟩
    change uv (u+2*((X/2:Nat):Int)+(v+Y-u)%2) (v+Y)=p
    have he : (y-u)%2=(x-u)%2 := by dsimp [x,y];omega
    rw [show v+(Y:Int)=y by omega,he]
    rw [show u+2*((X/2:Nat):Int)+(x-u)%2=x by omega]
    exact hxy
  · right
    have ha : a%2=1 := by omega
    have hX : X=2*(a/2) := by omega
    simp only [tailRow,ha,show (1 : Nat)≠0 by decide,↓reduceIte]
    apply List.mem_map.mpr
    refine ⟨Y/2,List.mem_range.mpr (by omega),?_⟩
    change uv (u+2*((a/2:Nat):Int)) (v+2*((Y/2:Nat):Int)+(u+2*((a/2:Nat):Int)-v)%2)=p
    rw [show u+2*((a/2:Nat):Int)=x by omega]
    have he : (x-v)%2=(y-v)%2 := by dsimp [x,y];omega
    rw [he,show v+2*((Y/2:Nat):Int)+(y-v)%2=y by omega]
    exact hxy

def InBox (p : Point) (u v : Int) (a b : Nat) : Prop :=
  u≤p.1+p.2 ∧ p.1+p.2<u+a ∧ v≤p.1-p.2 ∧ p.1-p.2<v+b

theorem gain_diagonal_box (s : State) (t n k a b : Nat) (u v : Int)
    (h : ∀ i<n, InBox (run s (t+i)).pos u v a b)
    (hk : cutoff k≤2*n.log2.log2) :
    n.log2*2^k≤(a*b+1)/2 := by
  rw [←diagonalBox_length u v a b]
  apply gain_window s n t k _ _ hk
  intro i hi
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h i hi
  exact mem_diagonalBox u v a b _ h₀ h₁ h₂ h₃

theorem budget_diagonal_box (s : State) (t n k a b : Nat) (u v : Int)
    (h : ∀ i<n, InBox (run s (t+i)).pos u v a b)
    (hk : budget k≤n.log2.log2) :
    n.log2*2^k≤2*(k+6)^2*((a*b+1)/2) := by
  rw [←diagonalBox_length u v a b]
  apply scaled_window s n t k _ _ hk
  intro i hi
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h i hi
  exact mem_diagonalBox u v a b _ h₀ h₁ h₂ h₃

#print axioms diagonalBox_length
#print axioms mem_diagonalBox
#print axioms gain_diagonal_box
#print axioms budget_diagonal_box
end LangtonsAnt.RangePower.BoxRate
