import SHITalgebra.Core.Storage.Partition
import SHITalgebra.Core.Storage.Arena

/-! 把已有的固定容量算法当作通用区间规则的一个客户。
只用算法的地址选择、入口不变量和实际分配结果，不调用 alloc_sound。 -/
namespace SHITalgebra.Arena
open Storage.Partition

def region (c : Config) (a : State) : Storage.Block := ⟨c.base, c.capacity, a.generation⟩

variable {c : Config} {a b : State} {s n size align : Nat}

theorem region_valid (ok : OK c a) : (region c a).valid a.store.memory := by
  rw [ok.backing]
  exact Storage.grant_valid _ _

theorem alloc_as_issue (ok : OK c a) (pass : alloc c a s n size align = some b) :
    issue (region c a) a.store s n (b.store.block s) = some b.store := by
  unfold alloc at pass
  dsimp only at pass
  split at pass
  case isFalse => contradiction
  rename_i gate
  obtain ⟨positive, fresh, fits⟩ := gate
  cases pass
  have mono := (aligned c a positive).1
  apply (issue_iff ok.covers ok.valid (region_valid ok)).mpr
  simp only [Storage.update, request, put, ↓reduceIte]
  refine ⟨?_, ?_, fresh, trivial⟩
  · simp [Inside, region, Nat.add_assoc, fits]
  · intro x alive
    have stop := (ok.inside x alive).2.1
    apply (apart_iff _ _).mp
    simp [apart]
    omega

-- 旧模型 Reset 会额外改变底层世代。仅为了撤销逻辑槽和旧别名，
-- 它使用的那一串 F 就已足够，既不要求游标单调，也不必重新授予底层字节。
theorem releases_suffice (ok : OK c a) :
    ∃ last, Storage.run a.store (Arena.releases a) = some last ∧
      last.memory = a.store.memory ∧ available last (region c a) = true ∧
      (∀ x, last.table.live x = false) ∧ (∀ p, last.table.refs p = none) := by
  obtain ⟨last, ran, same, empty, dead, gone⟩ :=
    release_all ok.covers ok.valid ok.once ok.refs
  exact ⟨last, ran, same, by simp [available, empty], dead, gone⟩

end SHITalgebra.Arena
