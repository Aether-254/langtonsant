import RailRack

/-!
# Parity on each stripe of a same-pose return

A signed change is odd at each actual difference, zero elsewhere.
The two head residues in the mod-four stripe law cancel. This gives
evenness for every stripe, including the stripes through the head.
-/
namespace LangtonsAnt.Hamming.Rails
open Ridge BoardTrace

theorem segment (s : State) {i j : Nat} (hp : (run s i).pos=(run s j).pos)
    (hd : (run s i).dir=(run s j).dir) (hn : i≠j) :
    ∃ R : Return, R.s.pos=(run s i).pos ∧
      ∀ q, R.Changed q ↔ (run s i).board q ≠ (run s j).board q := by
  rcases (show i<j ∨ j<i by omega) with h|h
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
    rw [run_add] at hp hd ⊢
    exact ⟨⟨run s i,n,by omega,hp.symm,hd.symm⟩,rfl,fun _ => Iff.rfl⟩
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
    rw [run_add] at hp hd ⊢
    exact ⟨⟨run s j,n,by omega,hp,hd⟩,hp.symm,fun _ => ne_comm⟩

theorem compare_pose (s : State) (c : Board) {i j : Nat} (hp : (run s i).pos=(run s j).pos)
    (hd : (run s i).dir=(run s j).dir)
    (he : ∃ q, (run s i).board q≠c q ∧ (run s j).board q=c q) :
    ∃ R : Return, R.s.pos=(run s i).pos ∧ ∀ q,
      R.Changed q ↔ Apart ((run s i).board q≠c q) ((run s j).board q≠c q) := by
  obtain ⟨q,hq,hq'⟩ := he
  obtain ⟨R,hr,h⟩ := segment s hp hd (by intro e;subst j;exact hq hq')
  exact ⟨R,hr,fun v => (h v).trans (diff _ _ (c v))⟩

def stripeTest (b : Bool) (x : Int) (f g : Board) (q : Point) :=
  decide (coord b q=x ∧ f q≠g q)

theorem parity_aux (b : Bool) (x : Int) (f g : Board) (xs : List Point) :
    stripe b x f g xs % 2 = ((xs.filter (stripeTest b x f g)).length : Int) % 2 := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    change (dye b x f g q+stripe b x f g xs)%2=_
    rw [List.filter_cons]
    have ht : dye b x f g q % 2 = if stripeTest b x f g q then 1 else 0 := by
      by_cases he : coord b q=x
      · rcases checkerSign_eq_one_or_neg_one q with hs|hs <;>
          cases hf : f q <;> cases hg : g q <;>
          simp [dye,change,delta,stripeTest,he,hf,hg,hs]
      · simp [dye,delta,stripeTest,he]
    cases hq : stripeTest b x f g q <;> simp [hq] at ht <;> simp <;> omega

theorem parity (R : Return) (b : Bool) (x : Int) {xs : List Point} (hd : xs.Nodup)
    (hc : ∀ q, R.Changed q → q∈xs) :
    (xs.filter (stripeTest b x R.s.board (run R.s R.n).board)).length % 2 = 0 := by
  have hs := stripe_run b x R.s R.n hd hc
  have hh : ray b x (run R.s R.n) = ray b x R.s := by
    simp only [ray,headPotY,headPot,R.head,R.dir]
  have := parity_aux b x R.s.board (run R.s R.n).board xs
  omega

theorem stripe_even (R : Return) (b : Bool) (x : Int) {ys : List Point}
    (hy : ys.Nodup) (he : ∀ q, q∈ys ↔ coord b q=x ∧ R.Changed q) : ys.length%2=0 := by
  obtain ⟨xs,hd,hc⟩ := run_cover R.s R.n
  let zs := xs.filter (stripeTest b x R.s.board (run R.s R.n).board)
  have h₁ : ys ⊆ zs := by
    intro q hq
    obtain ⟨ha,hb⟩ := (he q).mp hq
    exact List.mem_filter.mpr ⟨hc q hb,decide_eq_true ⟨ha,hb⟩⟩
  have h₂ : zs ⊆ ys := by
    intro q hq
    have h := (List.mem_filter.mp hq).2
    simp only [stripeTest,decide_eq_true_eq] at h
    exact (he q).mpr h
  have hd' : zs.Nodup := hd.filter _
  have hn : ys.length=zs.length :=
    Nat.le_antisymm (hy.length_le_of_subset h₁) (hd'.length_le_of_subset h₂)
  rw [hn]
  exact parity R b x hd hc

theorem no_triple (R : Return) {x a b z : Int} (ha : a≠b) (hz : a≠z) (hb : b≠z)
    (he : ∀ y, R.Changed (x,y) ↔ y=a ∨ y=b ∨ y=z) : False := by
  have hl : [(x,a),(x,b),(x,z)].Nodup := by simp [ha,hz,hb]
  have hh := stripe_even R false x hl (by
    rintro ⟨i,j⟩
    change _ ↔ i=x ∧ R.Changed (i,j)
    by_cases hi : i=x
    · subst i;simp [he]
    · simp [hi])
  exact (show 3%2≠0 by decide) hh

end LangtonsAnt.Hamming.Rails
