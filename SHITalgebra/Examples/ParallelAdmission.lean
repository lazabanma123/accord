import SHITalgebra.Derived.Algebra.ParallelAdmission

namespace SHITalgebra.E
open Capability (Key)
open Dep.Flow
open Storage.Interleave (Shuffle)
open Owner.Split (Event)
open Storage.SplitCommute (Tagged)

namespace AdmissionTests

def start : Dep.Flow.Code := .block [.event (.root 1 10 0 .value)]
def stop : Dep.Flow.Code := .block []
def rd : Event := ⟨1,.read⟩
def wr : Event := ⟨1,.write 7⟩
def task (a b : List Event) (ts : List Tagged) : Input := .part (.parallel start a b ts stop)
def useTask (p : Input) : Input := .loop (.branch (.seq p (.request 5)) (.request 6))

-- 串行资源判决相同，旁边放一个读者就可以区分两者。
theorem serial : SameCheck (Parallel.body [.inl rd]) (Parallel.body [.inl wr]) :=
  Parallel.body_eq (by simp [Parallel.touch,Storage.SplitCommute.event,rd,wr])

theorem nested : SameAdmission
    (useTask (task [rd] [rd] [.inl rd,.inr rd]))
    (useTask (task [rd,rd] [rd] [.inr rd,.inl rd,.inl rd])) := by
  have eq : Parallel.footprint [rd] = Parallel.footprint [rd,rd] := by
    apply Prod.ext <;> apply Set.ext <;> intro x <;>
      simp [Parallel.footprint,Parallel.touch,Parallel.writes]
  have h : SameAdmission (task [rd] [rd] [.inl rd,.inr rd])
      (task [rd,rd] [rd] [.inr rd,.inl rd,.inl rd]) :=
    SameAdmission.parallel eq rfl (by decide) (by decide)
  exact ((h.seq (fun _ => rfl)).branch (fun _ => rfl)).loop

theorem requirements_eq : requirements
    (useTask (task [rd] [rd] [.inl rd,.inr rd])) =
    requirements (useTask (task [rd,rd] [rd] [.inr rd,.inl rd,.inl rd])) :=
  SameAdmission.iff_requirements.mp nested

def valid := task [rd] [rd] [.inl rd,.inr rd]
def conflict := task [wr] [rd] [.inl wr,.inr rd]
def missing := task [rd,rd] [rd] [.inr rd,.inl rd]
def doubled := task [rd,rd] [rd] [.inr rd,.inl rd,.inl rd]
def accepted (host : List Capability.Key) (p : Input) := (check host (useTask p)).isSome

#guard accepted [5,6] valid
#guard accepted [6,5,6] doubled
#guard !(accepted [5,6] conflict)
#guard !(accepted [5,6] missing)
#guard !(accepted [5] valid)
#guard !(accepted [6] doubled)
#guard !(accepted [5,6] (task [⟨2,.read⟩] [] [.inl ⟨2,.read⟩]))
#guard !(accepted [5,6] (task [rd,wr] [] [.inl wr,.inl rd]))
#guard !(accepted [5,6] (task [rd] [wr] [.inl rd,.inr wr]))
#guard (check [5] (.request 5)).isSome
#guard (check [5] (.request 6)).isNone
#guard (check [] (.loop (.request 5))).isNone

end AdmissionTests
end SHITalgebra.E
