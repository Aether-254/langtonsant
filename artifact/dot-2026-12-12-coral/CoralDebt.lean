import CoralFive

/-!
# The last five-white path would require a third lane and an impossible echo

For winding at least two this diagram forces k=3. The dark
middle read after a needs a white predecessor. U is too late,
and the three other candidate whites occupy nonmatching lanes.
-/
namespace LangtonsAnt.OddTransit.Coral
open TwoCellDiagonal Comet Comet.Node
variable {P : Nat} {r : Nat → Bool} {t : Int}

private theorem shrink {k x y : Int} (h : k ∣ x) (e : x=y) : k ∣ y := e ▸ h

theorem debt (A : Scene P r t) (hk : 2 ≤ (wordDrift P r).1)
    (hz : A.z=Shore.orient) (g : A.flow.Draw [eta,d,b] [a,zeta]) : False := by
  have h2 : 2 ≤ (wordDrift P r).1 := by omega
  have x := (A.projection h2 (x:=U) (y:=eta) (g.sound (e:=(U,eta)) (by decide))).1
  have y := (A.projection h2 (x:=eta) (y:=d) (g.sound (e:=(eta,d)) (by decide))).1
  have z := (A.projection h2 (x:=d) (y:=b) (g.sound (e:=(d,b)) (by decide))).1
  have a₁ := A.from_white h2 (x:=a) (by decide) (by decide)
  have q := (A.from_white h2 (x:=b) (by decide) (by decide)).1
  have v := (A.projection h2 (x:=D) (y:=a) (g.sound (e:=(D,a)) (by decide))).1
  have az : A.link a zeta := g.sound (e:=(a,zeta)) (by decide)
  have u := (A.projection h2 az).1
  have j := (A.projection h2 (x:=zeta) (y:=C) (g.sound (e:=(zeta,C)) (by decide))).1
  have h := Int.dvd_sub (Int.dvd_add u j)
    (Int.dvd_add x (Int.dvd_add y (Int.dvd_add z (Int.dvd_add q a₁.1))))
  simp only [Meter.before,Scene.meter,dx,high,hz,Shore.orient,mate,↓reduceIte,
    Bool.false_eq_true] at h a₁ x y z v
  have he : (wordDrift P r).1 ∣ 3 := shrink h (by omega)
  have h3 : (wordDrift P r).1 = 3 := by
    have := Int.le_of_dvd (by decide) he
    by_cases h : (wordDrift P r).1=2
    · rw [h] at he
      exact False.elim ((by decide : ¬(2:Int) ∣ 3) he)
    · omega
  obtain ⟨i,m,hi,hl,hb⟩ := A.echo h2 az (by simp [lit,high,hz,Shore.orient])
  have hm := g.complete (i:=i) (j:=m) hi
  simp [edges,path,arcs,start,finish] at hm
  simp only [Meter.before,Scene.meter,h3] at hb x y z v a₁
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    first | omega | simp [lit,high,hz,Shore.orient] at hl

end LangtonsAnt.OddTransit.Coral
