import ScaleRank

/-!
# A quadrant with a cheap coordinate description

One strict-interior mark of exponent e contributes two coordinate
exponents to one quadrant. A ray mark contributes just one to each of
two quadrants. The vertex needs no coordinate information. The vertex
bit itself is still retained by including the vertex in the point list.
-/
namespace LangtonsAnt.Hamming.Scales

abbrev Shape := List (Nat × Nat)

def cost (a : Shape) := (a.map (fun t => t.1+t.2)).sum

def price (p : Point) (z : Tag) : Nat × Nat :=
  (if z.1.1 = p.1 then 0 else z.2, if z.1.2 = p.2 then 0 else z.2)

private def inside (r : Direction) (p q : Point) : Bool :=
  decide ((rotatePoint r p).1 ≤ (rotatePoint r q).1 ∧
          (rotatePoint r p).2 ≤ (rotatePoint r q).2)

def part (r : Direction) (p : Point) (zs : List Tag) : List Tag :=
  zs.filter fun z => inside r p z.1

theorem mem_part {r : Direction} {p : Point} {zs : List Tag} {z : Tag} :
    z ∈ part r p zs ↔ z ∈ zs ∧ Quadrant r p z.1 := by
  simp [part,inside,Quadrant]

private def fee (p : Point) (z : Tag) (r : Direction) :=
  if inside r p z.1 then (price p z).1 + (price p z).2 else 0

private theorem bill (p : Point) (z : Tag) :
    fee p z .north + fee p z .east + fee p z .south + fee p z .west ≤ 2*z.2 := by
  have tri (a b : Int) :
      (a ≤ b ∧ ¬ b ≤ a ∧ a ≠ b) ∨ (a ≤ b ∧ b ≤ a ∧ a = b) ∨ (¬ a ≤ b ∧ b ≤ a ∧ a ≠ b) :=
    by omega
  rcases tri z.1.1 p.1 with ⟨a,b,hx⟩ | ⟨a,b,hx⟩ | ⟨a,b,hx⟩ <;>
    rcases tri z.1.2 p.2 with ⟨c,d,hy⟩ | ⟨c,d,hy⟩ | ⟨c,d,hy⟩ <;>
    simp [fee,inside,rotatePoint,price,a,b,c,d,hx,hy] <;> omega

private theorem total (p : Point) (zs : List Tag) :
    cost ((part .north p zs).map (price p)) + cost ((part .east p zs).map (price p)) +
    cost ((part .south p zs).map (price p)) + cost ((part .west p zs).map (price p)) ≤
      2*(zs.map Prod.snd).sum := by
  induction zs with
  | nil => simp [part,cost]
  | cons z zs ih =>
    have he (r : Direction) :
        cost ((part r p (z::zs)).map (price p)) =
          fee p z r + cost ((part r p zs).map (price p)) := by
      cases h : inside r p z.1 <;> simp [part,h,cost,fee]
    have := bill p z
    rw [he,he,he,he,List.map_cons,List.sum_cons];omega

theorem cheap (p : Point) (zs : List Tag) {W : Nat} (hw : (zs.map Prod.snd).sum ≤ W) :
    ∃ r, cost ((part r p zs).map (price p)) ≤ W / 2 := by
  apply Classical.byContradiction
  intro h
  have h₁ := Nat.lt_of_not_le (fun he => h ⟨.north,he⟩)
  have h₂ := Nat.lt_of_not_le (fun he => h ⟨.east,he⟩)
  have h₃ := Nat.lt_of_not_le (fun he => h ⟨.south,he⟩)
  have h₄ := Nat.lt_of_not_le (fun he => h ⟨.west,he⟩)
  have := total p zs
  omega

end LangtonsAnt.Hamming.Scales
