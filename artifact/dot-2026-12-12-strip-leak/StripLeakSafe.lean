import StripLeakBase

/-!
# The discrepancy allowance on a row

The price after moving upward is at most 10. A downward move closes a
pair costing ≤5 and leaves a base price ≤6. Thus 11 units always pay
for a broken two-step projection.
-/

namespace LangtonsAnt.StripFive.Leak

def Safe (p : Bool) (r : Row) (q : Place) (l u : List Slot) (k : Nat) : Prop :=
  match q with
  | .below => charge l ≤ charge u + (price p r).base + 11*k
  | .above => ∀ a ∈ ports p, ∀ b ∈ ports (!p),
      charge (a::l) ≤ charge (b::u) + (price p r).over a b + 11*k
  | .here d x => ∀ a ∈ ports p, charge (a::l) ≤ charge u + r.pay p d x a + 11*k

variable {p d : Bool} {r : Row} {x : Slot} {z : Hop}
  {l u : List Slot} {k k' : Nat}

theorem Safe.stop (p r q k) : Safe p r q [] [] k := by
  cases q <;> simp [Safe,charge]

theorem Safe.enterUp (hx : x ∈ ports p) (hp : Safe p r (.here true x) l u k) :
    Safe p r .below (x::l) u k := by
  have hb := ((row_bound p r).2 x hx).1
  have := hp x hx
  simp only [Safe]
  omega

theorem Safe.enterDown (hx : x ∈ ports p) (hp : Safe p r (.here false x) l u k) :
    Safe p r .above l (x::u) k := by
  intro a ha b hb
  have hc := ((row_bound p r).2 x hx).2 a ha b hb
  have hh := hp a ha
  rw [charge]
  omega

private theorem capped : ∀ p a b c d e : Bool,
    (ports p).all (fun x => (ports (!p)).all (fun y =>
      decide ((price p ⟨a,b,c,d,e⟩).over x y ≤ 10))) = true := by
  decide +kernel

theorem ticket_bound {a b : Slot} (p : Bool) (r : Row)
    (ha : a ∈ ports p) (hb : b ∈ ports (!p)) :
    (price p r).over a b ≤ 10 := by
  have h := capped p r.a r.b r.c r.d r.e
  simp only [List.all_eq_true,decide_eq_true_eq] at h
  exact h a ha b hb

theorem Safe.exitUp (hh : r.hop d x=some z ∨ k'+1≤k) (ht : k'≤k)
    (hu : z.up=true) (hz : z.col∈ports (!p)) (hp : Safe p z.row .above l u k') :
    Safe p r (.here d x) l (z.col::u) k := by
  intro a ha
  have hi := hp a ha _ hz
  rcases hh with he|he
  · rw [Row.pay,he]
    simp only [hu,↓reduceIte]
    omega
  have := ticket_bound p z.row ha hz
  omega

theorem Safe.exitDown (hh : r.hop d x=some z ∨ k'+1≤k) (ht : k'≤k)
    (hu : z.up=false) (hp : Safe p z.row .below l u k') :
    Safe p r (.here d x) (z.col::l) u k := by
  intro a _
  simp only [Safe] at hp
  rw [charge]
  rcases hh with he|he
  · rw [Row.pay,he]
    simp only [hu,Bool.false_eq_true,↓reduceIte]
    omega
  have := (row_bound p z.row).1
  have hf (x y : Slot) : fee x y ≤ 5 := by cases x <;> cases y <;> decide
  have := hf a z.col
  omega

end LangtonsAnt.StripFive.Leak
