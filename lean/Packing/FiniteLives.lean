import Packing.FiniteLife0
import Packing.FiniteLife9
import Packing.FiniteLife15
import Packing.FiniteLife16
import Packing.FiniteLife17
import Packing.FiniteLife21
import Packing.FiniteLife22
import Packing.FiniteLife23
import Packing.FiniteLife24
import Packing.FiniteLife25
import Packing.FiniteLife26
import Packing.FiniteLife27
import Packing.FiniteLife31
import Packing.FiniteLife34

/-! Generated from finite_words.json by generate_obstructions.py. -/
namespace Packing.Dag

set_option maxRecDepth 60000
set_option maxHeartbeats 256000000
set_option Elab.async false

def extraTable : List (Team × ℕ) := [
  ([3, 4, 5, 5],11),
  ([3, 4, 5, 6],19),
  ([3, 4, 5, 7],19),
  ([3, 4, 7, 10, 10],19),
  ([3, 4, 7, 10, 11],31),
  ([3, 4, 7, 10, 12],33),
  ([3, 4, 7, 10, 13],33),
  ([3, 4, 7, 10, 14],33),
  ([3, 4, 7, 10, 15],33),
  ([3, 5, 6, 8, 8],19),
  ([3, 5, 6, 8, 9],31),
  ([3, 5, 6, 8, 10],31),
  ([3, 5, 6, 8, 11],31),
  ([3, 5, 7, 7, 7],14),
  ([3, 5, 7, 7, 8],23),
  ([3, 7, 8, 8, 9, 9],48),
  ([3, 7, 8, 8, 9, 10],62),
  ([4, 5, 5, 6, 6],15),
  ([4, 5, 5, 6, 7],19),
  ([4, 5, 5, 6, 8],25),
  ([4, 5, 5, 6, 9],25),
  ([4, 5, 7, 8, 9, 9],48),
  ([4, 5, 7, 8, 9, 10],62),
  ([4, 5, 7, 8, 9, 11],62),
  ([5, 5, 6, 7, 8, 8],41),
  ([5, 5, 6, 7, 8, 9],53),
  ([5, 6, 6, 7, 7, 7],24)]

theorem extraTable_sound {a : Team} {n : ℕ}
    (mem : (a,n) ∈ extraTable) : Lifetime a n := by
  simp only [extraTable,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact life0
  · exact life1
  · exact life2
  · exact life3
  · exact life4
  · exact life5
  · exact life6
  · exact life7
  · exact life8
  · exact life9
  · exact life10
  · exact life11
  · exact life12
  · exact life13
  · exact life14
  · exact life15
  · exact life16
  · exact life17
  · exact life18
  · exact life19
  · exact life20
  · exact life21
  · exact life22
  · exact life23
  · exact life24
  · exact life25
  · exact life26

#print axioms extraTable_sound

def shortTable : List (Team × ℕ) := [
  ([3, 4, 7, 9, 9],14),
  ([3, 4, 7, 9, 10],19),
  ([3, 4, 7, 9, 11],20),
  ([3, 4, 7, 9, 12],21),
  ([3, 4, 7, 9, 13],21),
  ([3, 4, 7, 9, 14],21),
  ([3, 4, 7, 9, 15],21),
  ([3, 4, 4, 4],5),
  ([3, 4, 4, 5],8),
  ([3, 4, 4, 6],8),
  ([3, 4, 4, 7],8),
  ([2, 3, 3],3),
  ([2, 3, 4],5),
  ([2, 3, 5],5)]

theorem shortTable_sound {a : Team} {n : ℕ}
    (mem : (a,n) ∈ shortTable) : Lifetime a n := by
  simp only [shortTable,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact life27
  · exact life28
  · exact life29
  · exact life30
  · exact life31
  · exact life32
  · exact life33
  · exact life34
  · exact life35
  · exact life36
  · exact life37
  · exact life38
  · exact life39
  · exact life40

#print axioms shortTable_sound


end Packing.Dag
